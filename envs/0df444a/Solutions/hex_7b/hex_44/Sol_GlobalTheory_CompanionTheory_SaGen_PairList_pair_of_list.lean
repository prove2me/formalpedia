-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SaGen.PairList.pair_of_list
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:37:56.174121+00:00
-- url     : https://prove2.me/submissions/6b471bcc-ef52-4ea3-a5d8-0490241013f9

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_ce.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ReflectionsGenerateSubgroup
import Theorems.hex_11.hex_5f.Thm_GlobalTheory_CompanionTheory_SaGen_PairList_qr_zero
import Theorems.hex_c6.hex_47.Thm_GlobalTheory_CompanionTheory_SaGen_PairList_det_qr
import Theorems.hex_f0.hex_10.Thm_GlobalTheory_CompanionTheory_SaGen_PairList_prod_claim
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 GlobalTheory.CompanionTheory.SaGen
open scoped TensorProduct Topology
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen GlobalTheory.CompanionTheory.SaGen.PairList
open Matrix
variable {R : Type} [CommRing R] {M : ℕ}
namespace GlobalTheory.CompanionTheory.SaGen.PairList
theorem _root_.solution : ∀ {R : Type} [CommRing R] (c : R →+* R), (∀ x, c (c x) = x) → ∀ {M : ℕ} (Jm : Matrix (Fin M) (Fin M) R), (∀ i j, c (Jm j i) = Jm i j) → ∀ a₀ : Fin M → R, IsUnit (Formalism.UG.hform c Jm a₀ a₀) → ∀ H : Subgroup (GL (Fin M) R), (∀ y ∈ Formalism.UG.UJ c Jm, IsQPair c Jm (y : Matrix (Fin M) (Fin M) R) → y ∈ H) → ∀ l : List (GL (Fin M) R), (∀ y ∈ l, y ∈ Formalism.UG.UJ c Jm ∧ IsQR c Jm (y : Matrix (Fin M) (Fin M) R)) → ((l.prod : GL (Fin M) R) : Matrix (Fin M) (Fin M) R).det = 1 → l.prod ∈ H := by
  intro R _ c hc M Jm hJ a₀ ha₀ H hH l hl hdet
  obtain ⟨n', hn'⟩ := ha₀.exists_left_inv
  obtain ⟨h, hhH, hdh, μ, hμ, g, hgU, hg, hprod⟩ := prod_claim c hc Jm hJ a₀ n' hn' H hH l hl
  have hμ1 : μ = 1 := by
    rw [hprod, Units.val_mul, Matrix.det_mul, hdh, one_mul, hg, det_qr] at hdet
    linear_combination hdet - (μ - 1) * hn'
  have hg1 : g = 1 := by
    apply Units.ext
    rw [hg, hμ1, sub_self, zero_mul, qr_zero, Units.val_one]
  rw [hprod, hg1, mul_one]
  exact hhH
end GlobalTheory.CompanionTheory.SaGen.PairList
