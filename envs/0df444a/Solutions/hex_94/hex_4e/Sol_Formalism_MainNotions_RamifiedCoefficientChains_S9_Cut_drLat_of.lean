-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.S9.Cut.drLat_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:27:39.163222+00:00
-- url     : https://prove2.me/submissions/6751e3c6-33f5-41c4-a4b2-597c424c26a9

import Mathlib
import Definitions.hex_10.hex_c9.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniformizerMemDeltaInvariants
import Definitions.hex_c2.hex_3d.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkDcrisLSumZero
import Definitions.hex_06.hex_86.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachQuotientCyclicDecomposition

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.Cut
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.LD
  Formalism.MainNotions.RamifiedCoefficientChains.S9.DCount
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n]
    (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.RamifiedCoefficientChains.S9.Cut
theorem _root_.solution (hπ : W.π₀ ∈ W.AΔ) (ha : DRRank W hπ) (hb : WachQuotientCyclicDecomposition W hπ) : DRLat W hπ := by
  intro d T₁ T₂ F b S η m hS i hi
  obtain ⟨m', hm', g, k, ⟨e, he⟩, htor, hlow⟩ := hb d T₁ T₂ F b S η m hS i hi
  have hA : Formalism.MainNotions.LiftingTheory.CaseA W := by
    unfold Formalism.MainNotions.RamifiedCoefficientChains.SetCS at hS
    exact hS.1

  let eK : K₀ ≃ₐ[Qp] K := AlgEquiv.ofBijective (IsScalarTower.toAlgHom Qp K₀ K) hA.1
  have hov : Formalism.MainNotions.LiftingTheory.Over W ((W.emb i).comp eK.symm.toAlgHom) i := by
    unfold Formalism.MainNotions.LiftingTheory.Over
    ext x
    show W.emb i (eK.symm (IsScalarTower.toAlgHom Qp K₀ K x)) = W.emb i x
    have hx : IsScalarTower.toAlgHom Qp K₀ K x = eK x := rfl
    rw [hx, AlgEquiv.symm_apply_apply]
  exact ⟨m', hm', g, k, ⟨e, he⟩, htor,
    ha d T₁ T₂ F b S η m hS i hi _ hov m' g k e (hlow _ hov)⟩
end Formalism.MainNotions.RamifiedCoefficientChains.S9.Cut
