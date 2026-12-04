-- Prove2me | solution 1 for GlobalTheory.QhtUnip.HeightBound.heightGL_bdd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:11:31.274354+00:00
-- url     : https://prove2.me/submissions/b7bc3967-fa2c-4430-a551-e545a6e5637f

import Mathlib
import Definitions.hex_cf.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisZero
import Definitions.hex_0f.hex_65.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ConjTransposeBoostMulSignatureMulBoost
import Definitions.hex_6f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightBoundedOfBoundedEntries
import Theorems.hex_80.hex_dd.Thm_GlobalTheory_QhtUnip_HeightBound_exists_common
import Theorems.hex_39.hex_57.Thm_GlobalTheory_QhtUnip_HeightBound_htFin_le_bd
import Theorems.hex_94.hex_e2.Thm_GlobalTheory_QhtUnip_HeightBound_htFin_eq_one_bd
import Theorems.hex_82.hex_92.Thm_GlobalTheory_QhtUnip_HeightBound_htInf_le_bd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.QhtUnip
noncomputable section
open GlobalTheory GlobalTheory.QhtUnip GlobalTheory.QhtUnip.HeightBound
variable {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E]
variable {n : ℕ}
namespace GlobalTheory.QhtUnip.HeightBound
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (n : ℕ) (ι : Type) (g : ι → GL (Fin n) (AE F E)),
    (∀ i j, (fun t => (g t : Matrix (Fin n) (Fin n) (AE F E)) i j) ∈ Bdd F E ι) →
    (∀ i j, (fun t => (((g t)⁻¹ : GL (Fin n) (AE F E)) : Matrix (Fin n) (Fin n) (AE F E)) i j) ∈ Bdd F E ι) →
    ∃ K : ℝ≥0, ∀ t, heightGL F (g t) ≤ K := by
  intro F E _ _ _ _ _ n ι g hg hg'
  obtain ⟨S, c, hc, h⟩ := exists_common (F := F) (E := E) (κ := (Fin n × Fin n) ⊕ (Fin n × Fin n))
    (fun k => Sum.elim (fun p t => (g t : Matrix (Fin n) (Fin n) (AE F E)) p.1 p.2)
      (fun p t => (((g t)⁻¹ : GL (Fin n) (AE F E)) : Matrix (Fin n) (Fin n) (AE F E)) p.1 p.2) k)
    (by rintro (⟨i, j⟩ | ⟨i, j⟩); exacts [hg i j, hg' i j])
  refine ⟨(∏ _w : InfinitePlace F, max 1 (Real.toNNReal (Real.sqrt (∑ _i : Fin n, ∑ _j : Fin n, (c : ℝ) ^ 2)))) *
    ∏ _v ∈ S, c, fun t => ?_⟩
  have e1 : ∀ i j, (g t : Matrix (Fin n) (Fin n) (AE F E)) i j ∈ bddA E S c := fun i j => h (Sum.inl (i, j)) t
  have e2 : ∀ i j, (((g t)⁻¹ : GL (Fin n) (AE F E)) : Matrix (Fin n) (Fin n) (AE F E)) i j ∈ bddA E S c :=
    fun i j => h (Sum.inr (i, j)) t
  unfold heightGL
  refine mul_le_mul' (Finset.prod_le_prod' fun w _ => htInf_le_bd (g t) e1 e2 w) ?_
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := S) ?_]
  · exact Finset.prod_le_prod' fun v _ => htFin_le_bd hc (g t) e1 e2 v
  · intro v hv
    by_contra hvS
    exact hv (htFin_eq_one_bd (g t) e1 e2 (fun h' => hvS (Finset.mem_coe.2 h')))
end GlobalTheory.QhtUnip.HeightBound
