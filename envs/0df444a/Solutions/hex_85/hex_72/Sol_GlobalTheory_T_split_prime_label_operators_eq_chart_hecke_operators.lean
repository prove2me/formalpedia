-- Prove2me | solution 1 for GlobalTheory.T.split_prime_label_operators_eq_chart_hecke_operators
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:09:26.496118+00:00
-- url     : https://prove2.me/submissions/4c6a0d28-af82-465e-8b8b-b2c2495d3e55

import Mathlib
import Definitions.hex_af.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPrimeLabelOperatorsEqChartHeckeOperators
import Definitions.hex_91.hex_94.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TransferOn
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPairingSingleNe
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_db.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPrimeLabelOperatorsEqChartHeckeOperatorsStatement
import Theorems.hex_ba.hex_0c.Thm_GlobalTheory_AdelicU_isCompact_stabLoc
import Theorems.hex_6c.hex_c5.Thm_GlobalTheory_AdelicU_isOpen_stabLoc
import Theorems.hex_7b.hex_82.Thm_GlobalTheory_ChainOnto_LabChart_heckeVec_chart
import Theorems.hex_d5.hex_dd.Thm_GlobalTheory_ChainOnto_LabChart_opOf_eq_sum_rep
import Theorems.hex_81.hex_db.Thm_GlobalTheory_ChainOnto_LabChart_revGL_conj_diagonal
import Theorems.hex_4a.hex_f4.Thm_GlobalTheory_ChainOnto_LabChart_revGL_mem
import Theorems.hex_28.hex_24.Thm_GlobalTheory_ChainOnto_dosetInd_comp_inv
import Theorems.hex_a8.hex_02.Thm_GlobalTheory_HeckeDual_exists_rep
import Theorems.hex_20.hex_bb.Thm_GlobalTheory_HeckeDual_isLattice_frameLat
import Theorems.hex_77.hex_1a.Thm_GlobalTheory_LFun_dosetInd_mul
import Theorems.hex_9e.hex_e4.Thm_GlobalTheory_SatHecke_Tj_eq_dosetInd
import Theorems.hex_7c.hex_60.Thm_GlobalTheory_SphPar_dualLab_splitLab_getD
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.RowTie GlobalTheory.SplitRead
noncomputable section
namespace GlobalTheory.SatHecke
open GlobalTheory.LatHecke GlobalTheory.LFun Formalism.UG
section Lemmas
variable {E : Type} [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E))
variable {w}
end Lemmas
end GlobalTheory.SatHecke
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory.ChainOnto GlobalTheory.LFun GlobalTheory.AdelicU GlobalTheory.PRep
open GlobalTheory.FinZeta (Gv embV Kv VacFin IsLocKer KerU)
open GlobalTheory.SphTheta (IsStd CayleyRule intMat liftPar)
open Formalism.UG (IsUnifV qV IsUnramInv GU KU IsInertAt Hecke IsCommensurated Tj SatU ordL Ov)
open Formalism.MainNotions.SchurIrreducible (IsSplit)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Hk3 (opOf hyp)
noncomputable section
noncomputable section
noncomputable section
noncomputable section
namespace GlobalTheory.ChainOnto.LabChart
theorem split_label_ops : ∀ (D : D7) (V : HSp D) (v : HeightOneSpectrum (𝓞 D.host.F)) (w : HeightOneSpectrum (𝓞 D.host.E)) (h : w.under (𝓞 D.host.F) = v), IsSplit (E := D.host.E) v → ∀ e, IsSplitChart D.sp.cm.sig V.gram (frameLat V) h e → ∀ (M : Type) [AddCommGroup M] [Module ℂ M] (π : GA D V →* Module.End ℂ M) (u : M), (∀ k ∈ Kv V v, π (embV V v k) u = u) → ∀ ϖ, IsUnifV D.host.E w ϖ → ∀ k ≤ V.rank, opOf π w (Finsupp.single (splitLab V.rank k) 1) u = heckeVec ((π.comp (embV V v)).comp e.symm.toMonoidHom) (KGL w V.rank) (fun g => Tj ℂ V.rank (Ov D.host.E w) ϖ k g⁻¹) u ∧ opOf π w (Finsupp.single (dualLab (splitLab V.rank k)) 1) u = heckeVec ((π.comp (embV V v)).comp e.symm.toMonoidHom) (KGL w V.rank) (Tj ℂ V.rank (Ov D.host.E w) ϖ k) u := by
  intro D V v w h _ e he M _ _ π x hx ϖ hϖ k hk
  classical
  obtain ⟨a, ha, hea⟩ := he.1
  have := GlobalTheory.HeckeDual.isLattice_frameLat V
  have hϖ0 : ϖ ≠ 0 := fun h0 => by simp [IsUnifV, h0] at hϖ
  have hv : Valued.v ϖ = WithZero.exp (-1 : ℤ) := hϖ
  have key : ∀ (d : Fin V.rank → ℤ) (t : GL (Fin V.rank) (w.adicCompletion D.host.E))
      (uu : Fin V.rank → w.adicCompletion D.host.E), Antitone d → (∀ i, Valued.v (uu i) = WithZero.exp (-d i)) →
      t.1 = Matrix.diagonal uu →
      opOf π w (Finsupp.single (List.ofFn d) 1) x =
        heckeVec ((π.comp (embV V v)).comp e.symm.toMonoidHom) (KGL w V.rank) (Formalism.UG.dosetInd ℂ (KGL w V.rank) t) x := by
    intro d t uu hd hu ht
    obtain ⟨R0, r1, r2⟩ := GlobalTheory.HeckeDual.exists_rep _ (isOpen_stabLoc D.sp.cm.sig V.gram (frameLat V) v)
      (isCompact_stabLoc D.sp.cm.sig V.gram (frameLat V) v) (e.symm t)
    have hg : (a⁻¹ * locMat D.sp.cm.sig V.gram h (e.symm t) * a).1 = Matrix.diagonal uu := by
      rw [← hea, MulEquiv.apply_symm_apply, ht]
    rw [opOf_eq_sum_rep h ha hd hu hg r1 r2 π x hx, heckeVec_chart he t r1 r2 π x hx]
  set n := V.rank with hn
  set tJ := Matrix.GeneralLinearGroup.mkOfDetNeZero (Formalism.UG.diagJ n ϖ k) (GlobalTheory.SatHecke.diagJ_det_ne hϖ k) with htJ
  have hTj : Tj ℂ n (Ov D.host.E w) ϖ k = Formalism.UG.dosetInd ℂ (KGL w n) tJ := GlobalTheory.SatHecke.Tj_eq_dosetInd hϖ k

  have hJ := key (fun i => if (i : ℕ) < k then 1 else 0) tJ (fun i => if (i : ℕ) < k then ϖ else 1)
    (fun i j hij => by
      have hij' : (i : ℕ) ≤ j := hij
      by_cases h1 : (i : ℕ) < k <;> by_cases h2 : (j : ℕ) < k <;> simp only [h1, h2, if_true, if_false] <;> omega)
    (fun i => by by_cases h1 : (i : ℕ) < k <;> simp [h1, hv])
    (by rw [htJ]; rfl)
  have hlJ : List.ofFn (fun i : Fin n => if (i : ℕ) < k then (1 : ℤ) else 0) = dualLab (splitLab n k) := by
    refine List.ext_getElem (by simp [dualLab, splitLab]; omega) fun i h1 h2 => ?_
    have := GlobalTheory.SphPar.dualLab_splitLab_getD n k i
    rw [List.getD_eq_getElem _ _ h2] at this
    simp [this]

  have huS : ∀ i : Fin n, (if n - k ≤ (i : ℕ) then ϖ⁻¹ else 1) ≠ 0 := fun i => by
    split_ifs
    · exact inv_ne_zero hϖ0
    · exact one_ne_zero
  set tS := Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.diagonal fun i : Fin n => if n - k ≤ (i : ℕ) then ϖ⁻¹ else 1)
    (by rw [Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.2 fun i _ => huS i) with htS
  have hS := key (fun i => if n - k ≤ (i : ℕ) then -1 else 0) tS (fun i => if n - k ≤ (i : ℕ) then ϖ⁻¹ else 1)
    (fun i j hij => by
      have hij' : (i : ℕ) ≤ j := hij
      by_cases h1 : n - k ≤ (i : ℕ) <;> by_cases h2 : n - k ≤ (j : ℕ) <;> simp only [h1, h2, if_true, if_false] <;> omega)
    (fun i => by by_cases h1 : n - k ≤ (i : ℕ) <;> simp [h1, hv])
    (by rw [htS]; rfl)
  have hlS : List.ofFn (fun i : Fin n => if n - k ≤ (i : ℕ) then (-1 : ℤ) else 0) = splitLab n k := by
    refine List.ext_getElem (by simp [splitLab]; omega) fun i h1 h2 => ?_
    simp only [List.getElem_ofFn, splitLab]
    by_cases hi : n - k ≤ i
    · rw [List.getElem_append_right (by simpa using hi)]
      simp [hi]
    · rw [List.getElem_append_left (by simp; omega)]
      simp [hi]
  have hinv : tJ⁻¹ = revGL _ n * tS * revGL _ n := by
    refine (eq_inv_of_mul_eq_one_right (Units.ext ?_)).symm
    rw [Units.val_mul, htS, revGL_conj_diagonal _ huS, Units.val_one, htJ]
    change Formalism.UG.diagJ n ϖ k * _ = 1
    rw [Formalism.UG.diagJ, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    have e1 : (n - k ≤ (i.rev : ℕ)) ↔ (i : ℕ) < k := by rw [Fin.val_rev]; omega
    by_cases h1 : (i : ℕ) < k
    · rw [if_pos h1, if_pos (e1.2 h1), mul_inv_cancel₀ hϖ0]
    · rw [if_neg h1, if_neg (mt e1.1 h1), mul_one]
  have hTinv : (fun g => Tj ℂ n (Ov D.host.E w) ϖ k g⁻¹) = Formalism.UG.dosetInd ℂ (KGL w n) tS := by
    rw [hTj, GlobalTheory.ChainOnto.dosetInd_comp_inv, hinv, dosetInd_mul (revGL_mem _) (revGL_mem _)]
  refine ⟨?_, ?_⟩
  · rw [← hlS, hS, hTinv]
  · rw [← hlJ, hJ, hTj]
end GlobalTheory.ChainOnto.LabChart
end
end
end
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory.ChainOnto GlobalTheory.LFun GlobalTheory.AdelicU GlobalTheory.PRep
open GlobalTheory.FinZeta (Gv embV Kv VacFin IsLocKer KerU)
open GlobalTheory.SphTheta (IsStd CayleyRule intMat liftPar)
open Formalism.UG (IsUnifV qV IsUnramInv GU KU IsInertAt Hecke IsCommensurated Tj SatU ordL Ov)
open Formalism.MainNotions.SchurIrreducible (IsSplit)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Hk3 (opOf hyp)
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (V : HSp D) (v : HeightOneSpectrum (𝓞 D.host.F)) (w : HeightOneSpectrum (𝓞 D.host.E)) (h : w.under (𝓞 D.host.F) = v), IsSplit (E := D.host.E) v → ∀ e, IsSplitChart D.sp.cm.sig V.gram (frameLat V) h e → ∀ (M : Type) [AddCommGroup M] [Module ℂ M] (π : GA D V →* Module.End ℂ M) (u : M), (∀ k ∈ Kv V v, π (embV V v k) u = u) → ∀ ϖ, IsUnifV D.host.E w ϖ → ∀ k ≤ V.rank, opOf π w (Finsupp.single (splitLab V.rank k) 1) u = heckeVec ((π.comp (embV V v)).comp e.symm.toMonoidHom) (KGL w V.rank) (fun g => Tj ℂ V.rank (Ov D.host.E w) ϖ k g⁻¹) u ∧ opOf π w (Finsupp.single (dualLab (splitLab V.rank k)) 1) u = heckeVec ((π.comp (embV V v)).comp e.symm.toMonoidHom) (KGL w V.rank) (Tj ℂ V.rank (Ov D.host.E w) ϖ k) u := by
  first | exact @GlobalTheory.ChainOnto.LabChart.split_label_ops | exact GlobalTheory.ChainOnto.LabChart.split_label_ops | (intros; apply GlobalTheory.ChainOnto.LabChart.split_label_ops <;> assumption)
