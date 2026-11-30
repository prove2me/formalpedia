-- Prove2me | solution 1 for GlobalTheory.ExtDict.ses_tensor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T21:50:49.667256+00:00
-- url     : https://prove2.me/submissions/40a7135e-fe33-4c61-b620-b8fb81b251e2

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_5b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomicTowerLevelGeneratorProperties
import Definitions.hex_fe.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemFixingSubgroupMaxUnramifiedOfMemLocalGalois

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
open TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ExtDict
variable {G : Type} [Group G] [TopologicalSpace G] {Qp LL O : Type} [Field Qp] [Field LL]
    [Algebra Qp LL] [CommRing O] [Algebra O LL] [TopologicalSpace LL]
variable {R : Type} [CommRing R] [Algebra O R]
namespace GlobalTheory.ExtDict
theorem _root_.solution {T Yt Z : LocLat G Qp LL O} (ι : LatHom T.L Yt.L) (π : LatHom Yt.L Z.L)
    (h : IsSESLat (Qp := Qp) ι π) :
    Function.Injective ((resT ι).lTensor R) ∧
      Function.Exact ((resT ι).lTensor R) ((resT π).lTensor R) := by
  obtain ⟨h1, -, h3, h4, h5⟩ := h
  have hi : Function.Injective (resT ι) := fun a b hab =>
    Subtype.ext (h1 (congrArg Subtype.val hab))
  have hs : Function.Surjective (resT π) := by
    rintro ⟨y, hy⟩
    obtain ⟨x, hx, rfl⟩ := h3 y hy
    exact ⟨⟨x, hx⟩, rfl⟩
  have he : Function.Exact (resT ι) (resT π) := by
    intro x
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := (h4 x).1 (congrArg Subtype.val hx)
      exact ⟨⟨y, h5 y (hy ▸ x.2)⟩, Subtype.ext hy⟩
    · rintro ⟨y, rfl⟩
      exact Subtype.ext ((h4 _).2 ⟨y, rfl⟩)
  haveI := Z.L.free
  exact ⟨LinearMap.lTensor_injective_of_exact_of_flat (resT π) hs (resT ι) hi he R,
    lTensor_exact R he hs⟩
end GlobalTheory.ExtDict
