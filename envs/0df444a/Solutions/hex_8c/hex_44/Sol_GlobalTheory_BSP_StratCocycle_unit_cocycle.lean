-- Prove2me | solution 1 for GlobalTheory.BSP.StratCocycle.unit_cocycle
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:20:19.708816+00:00
-- url     : https://prove2.me/submissions/a0c5880c-6c47-41d6-b525-40d4169c1b1a

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_fc.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Imports
import Definitions.hex_99.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinCoproductUnitCocycleIdentitiesStatement
import Definitions.hex_4e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyBreuilKisinPrismCoproductStatement
import Definitions.hex_bc.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsOrientedPrismUniformizerFrameBreuilKisinHomStatement
import Definitions.hex_14.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinEnvelopesAdicTopologicalBasisStatement
import Definitions.hex_5f.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinComparisonUnitCocycleEveryPrism
import Theorems.hex_cb.hex_8e.Thm_GlobalTheory_BSP_StratCocycle_unit_of_codiag
import Theorems.hex_78.hex_7e.Thm_GlobalTheory_BSP_StratCocycle_cocycle_of_triple
import Theorems.hex_08.hex_d2.Thm_GlobalTheory_BSP_IsCompl_self
import Theorems.hex_25.hex_df.Thm_GlobalTheory_PrincipalCompletion_complete
import Theorems.hex_cc.hex_73.Thm_GlobalTheory_T_breuilKisinCoproduct_unit_cocycle_identities
import Theorems.hex_67.hex_d2.Thm_GlobalTheory_T_breuilKisinEnvelopes_adicTopologicalBasis
import Theorems.hex_8a.hex_d7.Thm_GlobalTheory_T_isOrientedPrismUniformizerFrame_breuilKisinHom
import Theorems.hex_ec.hex_b4.Thm_GlobalTheory_T_nonempty_breuilKisinPrismCoproduct


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.StratCocycle
variable {l : ℕ} {R : Type} [CommRing R]
namespace GlobalTheory.BSP.StratCocycle
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K) (d : ℕ)
    (ρ : ↥(GK K) → Matrix (Fin d) (Fin d) ℤ_[l]) (τ : Ainf l) (s : Seed bk d ρ τ) (ht : Height s)
    (En : Env bk bk.prism (bk.toP bk.E) (bk.toP X)) (ε : Matrix (Fin d) (Fin d) En.Q.A),
    ht.Rel (BK.hf En.inl X) En.inl En.inr (ε.map (toDisc l (BK.hf En.inl X) bk.ρ₀)) →
    ∀ (B : Obj l ↥(OL K)), (∀ k : Hom En.Q B, k.comp En.inl = k.comp En.inr → ε.map k.f = 1) ∧
      ∀ k₁ k₂ k₃ : Hom En.Q B, k₁.comp En.inr = k₂.comp En.inl → k₁.comp En.inl = k₃.comp En.inl →
        k₂.comp En.inr = k₃.comp En.inr → ε.map k₁.f * ε.map k₂.f = ε.map k₃.f := by
  intro l _ K bk d ρ τ s ht En ε hrel B
  have cocB := GlobalTheory.T.breuilKisinCoproduct_unit_cocycle_identities l K bk d ρ τ s ht En ε hrel
  haveI : IsAdicComplete bk.J bk.S := bk.complete
  refine ⟨unit_of_codiag En.inl En.inr En.univ ε
    (fun Δ h => (cocB bk.prism (Hom.id _) Unit (TopBasis.self bk.J)).1 Δ h), fun k₁ k₂ k₃ h12 h13 h23 => ?_⟩
  exact (GlobalTheory.T.nonempty_breuilKisinPrismCoproduct l K bk En.Q _ _ (GlobalTheory.T.isOrientedPrismUniformizerFrame_breuilKisinHom l K bk En.Q En.inl)).elim fun En₂ =>
    (GlobalTheory.T.breuilKisinEnvelopes_adicTopologicalBasis l K bk En En₂).2.elim fun ι htb => htb.elim fun tb =>
      cocycle_of_triple En.inl En.inr En.univ En₂.inl En₂.inr En₂.univ ε
        (fun k₂₃ k₁₃ a b c => (cocB En₂.Q (En₂.inl.comp En.inl) ι tb).2 En₂.inl k₂₃ k₁₃ a b c)
        k₁ k₂ k₃ h12 h13 h23
end GlobalTheory.BSP.StratCocycle
