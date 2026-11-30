-- Prove2me | solution 1 for GlobalTheory.HerrClass.mem_of_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T19:42:44.327941+00:00
-- url     : https://prove2.me/submissions/73e9770f-eabe-4bc1-b357-9b5d8886a5b2

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_5b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomicTowerLevelGeneratorProperties
import Definitions.hex_db.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_T2SpaceLocalLatticeRepresentationSpace
import Theorems.hex_8a.hex_fd.Thm_GlobalTheory_Cyc_gen_dense


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HerrClass
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc TensorProduct
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.HerrClass
theorem _root_.solution {act : GQ l →* (PadicComplex l ≃+* PadicComplex l)} {χ : GQ l →* ℚ_[l]ˣ}
    (ha : IsActC act) (hχ : IsCyc χ) (K : FinExt l) {j : ℕ} (hj : Lev l j)
    {G' : Type} [Group G'] [TopologicalSpace G'] (e : G' →* GQ l) (he : Topology.IsInducing e)
    (U : Subgroup G') (hU : IsClosed (U : Set G')) (hH : ∀ h ∈ Hinf K, ∃ u ∈ U, e u = h)
    (g : G') (hgU : g ∈ U) (hg : IsGen χ K j (e g)) (σ : G') (hσ : e σ ∈ Gj K j) : σ ∈ U := by
  have h1 := ((gen_dense l act χ ha hχ K j hj).2 _ hg).2.2 hσ
  have h2 : e σ ∈ closure (e '' (U : Set G')) := by
    refine closure_mono ?_ h1
    rintro _ ⟨h, hh, a, rfl⟩
    obtain ⟨u, hu, rfl⟩ := hH h hh
    exact ⟨u * g ^ a, mul_mem hu (pow_mem hgU a), by rw [map_mul, map_pow]⟩
  have h3 : σ ∈ closure (U : Set G') := by
    rw [he.closure_eq_preimage_closure_image]; exact h2
  rwa [hU.closure_eq] at h3
end GlobalTheory.HerrClass
