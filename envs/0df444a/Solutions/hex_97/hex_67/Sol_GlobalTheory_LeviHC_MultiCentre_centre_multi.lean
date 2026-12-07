-- Prove2me | solution 1 for GlobalTheory.LeviHC.MultiCentre.centre_multi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:56:52.66236+00:00
-- url     : https://prove2.me/submissions/a8177a31-9241-485c-b173-172c14501772

import Mathlib
import Definitions.hex_6d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixMulVecBasis
import Definitions.hex_f0.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentreGeneratedByGelfand
import Theorems.hex_c7.hex_cc.Thm_GlobalTheory_LeviHC_MultiCentre_centre_of_commuting_families_sup
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar
open GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.LeviHC
open GlobalTheory GlobalTheory.LeviHC GlobalTheory.LeviHC.MultiCentre
variable {A : Type} [Ring A] [Algebra ℂ A] {n : ℕ}
namespace GlobalTheory.LeviHC.MultiCentre
theorem _root_.solution : RelativeCentre → ∀ (A : Type) [Ring A] [Algebra ℂ A] (ι : Type) [Finite ι] (n : ℕ)
    (X : ι → Fin n → Fin n → A),
    (∀ i, Formalism.REAL.GlRel (X i)) → (∀ i j, i ≠ j → ∀ a b c d, X i a b * X j c d = X j c d * X i a b) →
    ∀ z ∈ Algebra.adjoin ℂ (Set.range fun p : ι × Fin n × Fin n => X p.1 p.2.1 p.2.2),
      (∀ i a b, X i a b * z = z * X i a b) →
      z ∈ Algebra.adjoin ℂ (Set.range fun p : ι × ℕ => GlobalTheory.SmoothForms.gelfA (X p.1) p.2) := by
  intro hRC A _ _ ι _ n X hX hc z hz hzc
  classical
  letI := Fintype.ofFinite ι
  have hz' : z ∈ (Finset.univ : Finset ι).sup (fun i => Algebra.adjoin ℂ (genSet (X i))) ⊔ ⊥ := by
    rw [sup_bot_eq]
    refine (Algebra.adjoin_le ?_) hz
    rintro _ ⟨⟨i, a, b⟩, rfl⟩
    exact Finset.le_sup (f := fun i => Algebra.adjoin ℂ (genSet (X i))) (Finset.mem_univ i)
      (Algebra.subset_adjoin ⟨(a, b), rfl⟩)
  have h := centre_of_commuting_families_sup hRC X hX hc Finset.univ ⊥ (fun _ _ => bot_le) z hz' fun i _ =>
    (Subalgebra.mem_centralizer_iff ℂ).2 (by rintro _ ⟨⟨a, b⟩, rfl⟩; exact hzc i a b)
  rw [sup_bot_eq] at h
  refine (Finset.sup_le fun i _ => Algebra.adjoin_mono ?_) h
  rintro _ ⟨k, rfl⟩
  exact ⟨(i, k), rfl⟩
end GlobalTheory.LeviHC.MultiCentre
