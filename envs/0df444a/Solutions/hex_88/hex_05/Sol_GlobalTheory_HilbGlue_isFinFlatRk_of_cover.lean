-- Prove2me | solution 1 for GlobalTheory.HilbGlue.isFinFlatRk_of_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:13:14.200461+00:00
-- url     : https://prove2.me/submissions/ccd43e02-b100-46ce-9237-8ad6730060ed

import Mathlib
import Definitions.hex_d6.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHilbRep
import Definitions.hex_f0.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComapEqKerIff
import Definitions.hex_cf.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdealSheafDataOfCompatibleStatement
import Definitions.hex_56.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealSheafGlueOfOpenImmersionsStatement
import Definitions.hex_53.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertPointGlueOpenCover

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GlobalTheory.HilbertSch GlobalTheory.HilbGlue
open GlobalTheory GlobalTheory.HilbGlue
namespace GlobalTheory.HilbGlue
theorem _root_.solution {V Y : Scheme.{0}} (g : V ⟶ Y) (𝒰 : Y.OpenCover) (r : ℕ)
    (h : ∀ i, ∃ (Q : Scheme.{0}) (p : Q ⟶ V) (q : Q ⟶ 𝒰.X i), IsPullback p q g (𝒰.f i) ∧ IsFinFlatRk q r) :
    IsFinFlatRk g r := by
  choose Q p q hP hq using h
  have i1 : IsZariskiLocalAtTarget @IsFinite.{0} := by
    set_option backward.isDefEq.respectTransparency.types false in exact inferInstance
  have i2 : IsZariskiLocalAtTarget @Flat.{0} := HasRingHomProperty.instIsZariskiLocalAtTarget (P := @Flat.{0})
  have hq' : ∀ i, IsFinFlatRk (pullback.snd g (𝒰.f i)) r := fun i => by
    rw [← (hP i).isoPullback_inv_snd]
    exact (hq i).iso_comp _
  have hF : IsFinite g := IsZariskiLocalAtTarget.of_openCover (P := @IsFinite) 𝒰 fun i => (hq' i).1
  have hL : Flat g := IsZariskiLocalAtTarget.of_openCover (P := @Flat) 𝒰 fun i => (hq' i).2.1
  refine ⟨hF, hL, fun y => ?_⟩
  obtain ⟨i, y', rfl⟩ := 𝒰.exists_eq y
  rw [← Scheme.Hom.finrank_of_isPullback (p i) (q i) g (𝒰.f i) (hP i) y', (hq i).2.2]
end GlobalTheory.HilbGlue
