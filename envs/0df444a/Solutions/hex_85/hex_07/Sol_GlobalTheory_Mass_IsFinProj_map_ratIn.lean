-- Prove2me | solution 1 for GlobalTheory.Mass.IsFinProj.map_ratIn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:13:53.377445+00:00
-- url     : https://prove2.me/submissions/50697946-d067-4421-8086-9a838d81f725

import Mathlib
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_b0.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsCompactLatticeStabilizerBoundedReal
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_a4.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ClassMassEqSumOfBijective
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_bb.hex_38.Thm_Formalism_UG_Final_BCMem
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.UG
open GlobalTheory GlobalTheory.Mass
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain MeasureTheory
open scoped TensorProduct Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E)
variable {σ J} {π : HA (AF F) σ J →* HA (Af F) σ J}
namespace GlobalTheory.Mass
namespace IsFinProj
theorem _root_.solution (h : IsFinProj σ J π) : (ratIn (AF F) σ J).map π = ratIn (Af F) σ J := by
  ext b
  constructor
  · rintro ⟨x, ⟨u, hu, e⟩, rfl⟩
    refine ⟨u, hu, ?_⟩
    have hx := h x
    change _ = bc _ ((HR (AF F) σ J).subtype x) at hx
    rw [← e] at hx
    exact hx.symm
  · rintro ⟨u, hu, e⟩
    have hm : bc (inclR (F := F) (AF F)) u ∈ HR (AF F) σ J :=
      Formalism.UG.Final.BCMem _ _ (Fin M) (σ : E →+* E) (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sigR (AF F) σ) (inclR (AF F))
        (RingHom.ext fun _ => rfl) J u hu
    exact ⟨⟨_, hm⟩, ⟨u, hu, rfl⟩, Subtype.ext ((h _).trans e)⟩
end IsFinProj
end GlobalTheory.Mass
