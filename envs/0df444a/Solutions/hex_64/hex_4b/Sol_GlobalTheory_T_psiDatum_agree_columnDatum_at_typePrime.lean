-- Prove2me | solution 1 for GlobalTheory.T.psiDatum_agree_columnDatum_at_typePrime
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:58:46.455932+00:00
-- url     : https://prove2.me/submissions/d503be9e-21fe-442d-ad03-bf137f2cf230

import Mathlib
import Definitions.hex_38.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PsiDatumAgreeColumnDatumAtTypePrime
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PhiTopAgree
import Definitions.hex_c7.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PsiDatumAgreeColumnDatumAtTypePrimeStatement
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_1e.hex_fe.Thm_Formalism_L2_Col_reduction_eq_zero_of_not_integral
import Theorems.hex_a2.hex_7f.Thm_GlobalTheory_StepData_intM_of_mem_KO
import Theorems.hex_24.hex_7b.Thm_GlobalTheory_StepData_valuation_det_of_mem_KO
import Theorems.hex_47.hex_6d.Thm_GlobalTheory_SymBridge_ComplRes_dvd_of_v
import Theorems.hex_d0.hex_5a.Thm_GlobalTheory_SymBridge_ComplRes_exists_rep_one
import Theorems.hex_49.hex_21.Thm_GlobalTheory_SymBridge_ComplRes_q_mem
import Theorems.hex_7e.hex_e0.Thm_GlobalTheory_SymBridge_ComplRes_q_ne_zero
import Theorems.hex_52.hex_97.Thm_GlobalTheory_SymBridge_ComplRes_q_not_mem_sq
import Theorems.hex_30.hex_13.Thm_GlobalTheory_SymBridge_ComplRes_rep
import Theorems.hex_4b.hex_3d.Thm_GlobalTheory_SymBridge_ComplRes_v_div_q
import Theorems.hex_7f.hex_42.Thm_GlobalTheory_SymBridge_ComplRes_v_eq_one_iff_red
import Theorems.hex_49.hex_19.Thm_GlobalTheory_SymBridge_ComplRes_v_int_le_one
import Theorems.hex_6e.hex_3b.Thm_GlobalTheory_SymBridge_ComplRes_v_lt_one_iff_red
import Theorems.hex_b3.hex_6f.Thm_GlobalTheory_SymBridge_PhiAgreeProof_det_mem_of_intM
import Theorems.hex_30.hex_d2.Thm_GlobalTheory_SymBridge_PhiAgreeProof_det_zPos
import Theorems.hex_a5.hex_2f.Thm_GlobalTheory_SymBridge_PhiAgreeProof_exists_KO_of_det
import Theorems.hex_7c.hex_45.Thm_GlobalTheory_SymBridge_PhiAgreeProof_places_iff_pattern
import Theorems.hex_7c.hex_14.Thm_GlobalTheory_SymBridge_PhiAgreeProof_symmetricLevelCharacter_rationalPoint_eq_residue
import Theorems.hex_e9.hex_d7.Thm_GlobalTheory_SymBridge_PhiAgreeProof_zPos_equiv
import Theorems.hex_d2.hex_72.Thm_GlobalTheory_SymBridge_PhiAgreeProof_zPos_ixSucc_inl
import Theorems.hex_d0.hex_72.Thm_GlobalTheory_SymBridge_PsiStep_joinCol_apply
import Theorems.hex_b3.hex_5b.Thm_GlobalTheory_SymBridge_PsiStep_om_one_one
import Theorems.hex_b0.hex_d7.Thm_GlobalTheory_SymBridge_PsiStep_q_mem
import Theorems.hex_c1.hex_6f.Thm_GlobalTheory_SymBridge_PsiStep_q_ne_zero
import Theorems.hex_b7.hex_bb.Thm_GlobalTheory_T_completionChain_lattice_entries_agree
import Theorems.hex_92.hex_6f.Thm_GlobalTheory_T_iteratedDepthOneLevel_character_closed_form
import Theorems.hex_ef.hex_f5.Thm_GlobalTheory_T_symmetricLevelChain_pattern_iterated
import Theorems.hex_9c.hex_43.Thm_P2M_GlobalTheory_SymBridge_ComplRes_coe_nat__25ece2696984
import Theorems.hex_d3.hex_3f.Thm_P2M_GlobalTheory_SymBridge_ComplRes_residue_eq_zero_iff__7d5abb9d15da
import Theorems.hex_fe.hex_a0.Thm_P2M_GlobalTheory_SymBridge_PhiAgreeProof_intAt_natCast__a2a3dee24d1e
import Theorems.hex_51.hex_d0.Thm_P2M_GlobalTheory_SymBridge_PhiAgreeProof_intAt_one__ad87def2345f
import Theorems.hex_e0.hex_52.Thm_P2M_GlobalTheory_SymBridge_PhiAgreeProof_intAt_sub__db10dd4ab633
import Theorems.hex_cc.hex_fa.Thm_P2M_GlobalTheory_SymBridge_PhiAgreeProof_intAt_zero__dcc328b81f12
import Theorems.hex_18.hex_c9.Thm_P2M_GlobalTheory_SymBridge_PhiAgreeProof_redP_eq_iff__ac72657c00ae
import Theorems.hex_b8.hex_e7.Thm_P2M_GlobalTheory_SymBridge_PhiAgreeProof_redP_zero__b9563ccf1adb
import Theorems.hex_1b.hex_00.Thm_P2M_GlobalTheory_SymBridge_PhiAgreeProof_reduction_one__3ef8d164658a
import Theorems.hex_aa.hex_e1.Thm_P2M_GlobalTheory_SymBridge_PsiStep_reduction_one__b6a56d0dafeb
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section RedLemmas
variable {E : Type} [Field E] [NumberField E]
end RedLemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section RedLemmas
variable {E : Type} [Field E] [NumberField E]
end RedLemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section RedLemmas
variable {E : Type} [Field E] [NumberField E]
end RedLemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section RedLemmas
variable {E : Type} [Field E] [NumberField E]
end RedLemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section RedLemmas
variable {E : Type} [Field E] [NumberField E]
end RedLemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section RedLemmas
variable {E : Type} [Field E] [NumberField E]
end RedLemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
noncomputable section
namespace GlobalTheory.SymBridge.PsiStep
section Red
variable {E : Type} [Field E] [NumberField E] (P : HeightOneSpectrum (𝓞 E))
theorem intAt_q : IntAt P (qOf P : E) := by
  have := IntAt.coe P ((qOf P : ℕ) : 𝓞 E)
  rwa [map_natCast] at this
end Red
end GlobalTheory.SymBridge.PsiStep
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section RedLemmas
variable {E : Type} [Field E] [NumberField E]
end RedLemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
noncomputable section
namespace GlobalTheory.SymBridge.PsiStep
section Red
variable {E : Type} [Field E] [NumberField E] (P : HeightOneSpectrum (𝓞 E))
theorem reduction_natCast_eq_zero : redP P (qOf P : E) = 0 := by
  have := reduction_coe P ((qOf P : ℕ) : 𝓞 E)
  rw [map_natCast] at this
  rw [this]
  exact Ideal.Quotient.eq_zero_iff_mem.2 (q_mem P)
end Red
end GlobalTheory.SymBridge.PsiStep
end
end
section
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
noncomputable section
namespace GlobalTheory.SymBridge.PsiStep
section Red
variable {E : Type} [Field E] [NumberField E] (P : HeightOneSpectrum (𝓞 E))
theorem pow_red (k : ℕ) : IntAt P ((qOf P : E) ^ (k + 1)) ∧ redP P ((qOf P : E) ^ (k + 1)) = 0 := by
  induction k with
  | zero =>
    rw [zero_add, pow_one]
    exact ⟨intAt_q P, reduction_natCast_eq_zero P⟩
  | succ k ih =>
    rw [pow_succ]
    exact ⟨ih.1.mul (intAt_q P), by rw [reduction_mul ih.1 (intAt_q P), ih.2, zero_mul]⟩
end Red
end GlobalTheory.SymBridge.PsiStep
end
end
section
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
noncomputable section
namespace GlobalTheory.SymBridge.PsiStep
section Red
variable {E : Type} [Field E] [NumberField E] (P : HeightOneSpectrum (𝓞 E))
theorem valuation_one₂ : LocE.vP P (qOf P) (1 : E) = 0 := by
  have hq0 := q_ne_zero P
  have hex : ∃ z : ℤ, IsUnit (redP P ((1 : E) / (qOf P : E) ^ z)) :=
    ⟨0, by rw [zpow_zero, div_one, reduction_one']; exact isUnit_one⟩
  have hspec : IsUnit (redP P ((1 : E) / (qOf P : E) ^ LocE.vP P (qOf P) (1 : E))) := by
    unfold LocE.vP
    exact Classical.epsilon_spec hex
  by_contra hne
  obtain ⟨k, hk | hk⟩ := Int.eq_nat_or_neg (LocE.vP P (qOf P) (1 : E))
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [hk, zpow_natCast] at hspec
    by_cases hI' : IntAt P ((1 : E) / (qOf P : E) ^ (k' + 1))
    · have e : (qOf P : E) ^ (k' + 1) * (1 / (qOf P : E) ^ (k' + 1)) = 1 := by field_simp
      have h0 : redP P ((qOf P : E) ^ (k' + 1) * (1 / (qOf P : E) ^ (k' + 1))) = 0 := by
        rw [reduction_mul (pow_red P k').1 hI', (pow_red P k').2, zero_mul]
      rw [e, reduction_one'] at h0
      exact one_ne_zero h0
    · rw [reduction_eq_zero_of_not_integral P hI'] at hspec
      exact not_isUnit_zero hspec
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [hk, _root_.zpow_neg, zpow_natCast, div_inv_eq_mul, one_mul, (pow_red P k').2] at hspec
    exact not_isUnit_zero hspec
end Red
end GlobalTheory.SymBridge.PsiStep
end
end
section
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
noncomputable section
namespace GlobalTheory.SymBridge.PsiStep
section Red
variable {E : Type} [Field E] [NumberField E] (P : HeightOneSpectrum (𝓞 E))
theorem locChar_one_ne {K : Type} [Field K] (cq : K) (χ : (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ) :
    LocE.locChar (qOf P) cq χ (1 : E) ≠ 0 := by
  unfold LocE.locChar
  rw [valuation_one₂, zpow_zero, zpow_zero, one_mul, div_one]
  unfold LocE.unitV
  rw [dif_pos (by rw [reduction_one']; exact isUnit_one)]
  exact Units.ne_zero _
end Red
end GlobalTheory.SymBridge.PsiStep
end
end
section
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
noncomputable section
namespace GlobalTheory.SymBridge.PsiStep
section Main
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S₀ : Set ℕ}
  (mu : Tup X.F X.E X.K S₀) (cst : LocCst X (rowSG Pr sel mu)) (P : rowSG Pr sel mu)
theorem omPhi_one_one (i : ℕ) (x : HomE X.E (R.N i + cOf R i) (R.N (i + 1) + cOf R (i + 1))) :
    omPhi Ch sel mu cst i P 1 1 x = PhiAt Ch mu cst.sharp i P.1 x := by
  have hm : muAt Ch sel mu cst i P 1 ≠ 0 := by
    unfold muAt
    exact locChar_one_ne _ _ _
  unfold omPhi Loc.om
  rw [map_one, map_one, Units.val_one, valuation_one₂]
  rw [mul_inv_cancel₀ hm]
  simp only [neg_zero, zero_mul, zpow_zero, one_mul]
  rfl
end Main
end GlobalTheory.SymBridge.PsiStep
end
end
section
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
noncomputable section
namespace GlobalTheory.SymBridge.PsiStep
theorem withCol_toLoc {E k : Type} [Field E] [NumberField E] [StarRing E]
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (ι : E →+* k)
    {A B : Type} {n' n c' c : ℕ} (e : A ≃ Fin n) (e' : B ≃ Fin n') (hc' : c' = 0 + 1) (hc : c = 0)
    (x₀ : HomE E n' n) (y' : Sp E n) :
    withCol (toLoc ι e e' x₀) (fun a => ι (y' (e a))) =
      toLoc ι ((e.sumCongr (finCongr hc.symm)).trans finSumFinEquiv) ((e'.sumCongr (finCongr hc'.symm)).trans finSumFinEquiv)
        (joinCol (c' := c') (c := c) x₀ y') := by
  subst hc' hc
  ext (r | r) (j | j)
  · simp only [withCol, fromBlocks_apply₁₁, toLoc, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl,
      finSumFinEquiv_apply_left, joinCol_apply]
    have h1 : (fun l : Fin n' => (Pi.single (Fin.castAdd (0 + 1) (e' j)) (1 : E) : Fin (n' + (0 + 1)) → E)
        (Fin.castAdd (0 + 1) l)) = Pi.single (e' j) 1 := by
      funext l
      simp only [Pi.single_apply, Fin.ext_iff, Fin.val_castAdd]
    have h2 : atNL E (n' + (0 + 1)) n' (Pi.single (Fin.castAdd (0 + 1) (e' j)) 1) = 0 := by
      have hj := (e' j).isLt
      unfold atNL
      rw [dif_pos (by omega)]
      simp only [LinearMap.coe_proj, Function.eval, Pi.single_apply, Fin.ext_iff, Fin.val_castAdd]
      rw [if_neg (by omega)]
    rw [h1, h2, zero_mul, add_zero]
  · simp only [withCol, fromBlocks_apply₁₂, toLoc, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
      finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, joinCol_apply]
    have h1 : (fun l : Fin n' => (Pi.single (Fin.natAdd n' (finCongr (rfl : 0 + 1 = 0 + 1) j)) (1 : E) : Fin (n' + (0 + 1)) → E)
        (Fin.castAdd (0 + 1) l)) = 0 := by
      funext l
      have hl := l.isLt
      simp only [Pi.single_apply, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd, Pi.zero_apply]
      rw [if_neg (by omega)]
    have h2 : atNL E (n' + (0 + 1)) n' (Pi.single (Fin.natAdd n' (finCongr (rfl : 0 + 1 = 0 + 1) j)) 1) = 1 := by
      unfold atNL
      rw [dif_pos (by omega)]
      simp only [LinearMap.coe_proj, Function.eval, Pi.single_apply, Fin.ext_iff, Fin.val_natAdd]
      rw [if_pos (by omega)]
    rw [h1, map_zero, Pi.zero_apply, h2, one_mul]
    rw [zero_add (y' (e r))]
    rfl
  · exact r.elim0
  · exact r.elim0
end GlobalTheory.SymBridge.PsiStep
end
end
section
open MeasureTheory ValuativeRel Matrix
noncomputable section
namespace GlobalTheory.StepData
open GlobalTheory.SplitWeil GlobalTheory.RootEx
section Plain
variable {k : Type*} [Field k]
variable {a b t : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype t] [DecidableEq t]
end Plain
end GlobalTheory.StepData
end
end
section
open MeasureTheory ValuativeRel Matrix
noncomputable section
namespace GlobalTheory.StepData
open GlobalTheory.SplitWeil GlobalTheory.RootEx
section Plain
variable {k : Type*} [Field k]
variable {a b t : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype t] [DecidableEq t]
end Plain
end GlobalTheory.StepData
end
end
section
open MeasureTheory ValuativeRel Matrix
noncomputable section
namespace GlobalTheory.StepData
open GlobalTheory.SplitWeil GlobalTheory.RootEx
section Plain
variable {k : Type*} [Field k]
variable {a b t : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype t] [DecidableEq t]
end Plain
end GlobalTheory.StepData
end
end
section
open MeasureTheory ValuativeRel Matrix
noncomputable section
namespace GlobalTheory.StepData
open GlobalTheory.SplitWeil GlobalTheory.RootEx
section Local
variable {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {a b t : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype t] [DecidableEq t]
namespace TypeDatum
variable (P : TypeDatum k a)
omit [Fintype t] [DecidableEq t]
end TypeDatum
end Local
end GlobalTheory.StepData
end
end
section
open MeasureTheory ValuativeRel Matrix
noncomputable section
namespace GlobalTheory.StepData
open GlobalTheory.SplitWeil GlobalTheory.RootEx
section Local
variable {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {a b t : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype t] [DecidableEq t]
namespace TypeDatum
variable (P : TypeDatum k a)
end TypeDatum
end Local
end GlobalTheory.StepData
end
end
section
open MeasureTheory ValuativeRel Matrix
noncomputable section
namespace GlobalTheory.StepData
open GlobalTheory.SplitWeil GlobalTheory.RootEx
section Local
variable {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {a b t : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype t] [DecidableEq t]
namespace TypeDatum
variable (P : TypeDatum k a)
omit [Fintype t] [DecidableEq t]
end TypeDatum
end Local
end GlobalTheory.StepData
end
end
section
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
noncomputable section
namespace GlobalTheory.SymBridge.ComplRes
variable {E k : Type} [Field E] [NumberField E] [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {P : HeightOneSpectrum (𝓞 E)} {q : ℕ} {ι : E →+* k} {ϖ : kˣ}
theorem v_nat_le_one (h : IsCompl P q ι ϖ) (i : ℕ) : valuation k (i : k) ≤ 1 := by
  have := v_int_le_one h (i : 𝓞 E); rwa [coe_nat', map_natCast] at this
end GlobalTheory.SymBridge.ComplRes
end
end
section
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
noncomputable section
namespace GlobalTheory.SymBridge.ComplRes
variable {E k : Type} [Field E] [NumberField E] [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {P : HeightOneSpectrum (𝓞 E)} {q : ℕ} {ι : E →+* k} {ϖ : kˣ}
theorem resCard_eq (h : IsCompl P q ι ϖ) (hu : GlobalTheory.IndefiniteRowSideFullHecke.FramePositiveSum.IsUnif ϖ) : resCard k = q := by
  have hmem : ∀ i : ℕ, (i : k) ∈ 𝒪[k] := fun i => (Valuation.mem_integer_iff _ _).mpr (v_nat_le_one h i)
  let f : Fin q → 𝓀[k] := fun i => IsLocalRing.residue 𝒪[k] ⟨((i : ℕ) : k), hmem i⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro i j hij
      have h1 : IsLocalRing.residue 𝒪[k] (⟨((i : ℕ) : k), hmem i⟩ - ⟨((j : ℕ) : k), hmem j⟩) = 0 := by
        rw [map_sub]; exact sub_eq_zero.mpr hij
      rw [residue_eq_zero_iff', hu] at h1
      have hd : valuation k ((((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) : ℤ) : k) ≤ valuation k (ϖ : k) ^ 1 := by
        rw [pow_one]; push_cast; exact h1
      have := dvd_of_v h hu 1 _ hd
      have hmod : (j : ℕ) ≡ (i : ℕ) [MOD q ^ 1] := by
        rw [Nat.modEq_iff_dvd]; push_cast at this ⊢; exact this
      exact Fin.ext (hmod.eq_of_lt_of_lt (by simpa using j.2) (by simpa using i.2)).symm
    · intro z
      obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective z
      obtain ⟨i, hi, hv⟩ := exists_rep_one h hu (x : k) ((Valuation.mem_integer_iff _ _).mp x.2)
      refine ⟨⟨i, hi⟩, ?_⟩
      show IsLocalRing.residue 𝒪[k] _ = _
      rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff']
      have e : ((⟨((i : ℕ) : k), hmem i⟩ - x : 𝒪[k]) : k) = - ((x : k) - i) := by
        simp
      rw [e, Valuation.map_neg, hu]; exact hv
  unfold resCard
  rw [← Nat.card_eq_of_bijective f hbij, Nat.card_eq_fintype_card, Fintype.card_fin]
end GlobalTheory.SymBridge.ComplRes
end
end
section
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
noncomputable section
namespace GlobalTheory.SymBridge.ComplRes
variable {E k : Type} [Field E] [NumberField E] [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {P : HeightOneSpectrum (𝓞 E)} {q : ℕ} {ι : E →+* k} {ϖ : kˣ}
theorem residues : ∀ (E k : Type) [Field E] [NumberField E] [StarRing E] [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (P : HeightOneSpectrum (𝓞 E)) (q : ℕ) (ι : E →+* k) (ϖ : kˣ),
    IsCompl P q ι ϖ → GlobalTheory.IndefiniteRowSideFullHecke.FramePositiveSum.IsUnif ϖ →
      (∀ a, valuation k (ι a) < 1 ↔ IntAt P (a / (q : E))) ∧
      (∀ a, IntAt P a → (valuation k (ι a) < 1 ↔ redP P a = 0)) ∧
      (∀ a, IntAt P a → (valuation k (ι a) = 1 ↔ IsUnit (redP P a))) ∧
      (q : E) ≠ 0 ∧ ((q : ℕ) : 𝓞 E) ∈ P.asIdeal ∧ ((q : ℕ) : 𝓞 E) ∉ P.asIdeal ^ 2 ∧ resCard k = q ∧
      ∀ (n : ℕ) (x : k), x ∈ 𝒪[k] → ∃! i : ℕ, i < q ^ n ∧ valuation k (x - (i : k)) ≤ valuation k ((ϖ : k) ^ n) := by
  intro E k _ _ _ _ _ _ _ P q ι ϖ h hu
  exact ⟨v_div_q h hu, fun a ha => v_lt_one_iff_red h hu ha, fun a ha => v_eq_one_iff_red h hu ha, q_ne_zero h, q_mem h,
    q_not_mem_sq h hu, resCard_eq h hu, fun n x hx => rep h hu n x hx⟩
end GlobalTheory.SymBridge.ComplRes
end
end
section
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.residues_of_completionAtPrimeWithUniformizer : ∀ (E k : Type) [Field E] [NumberField E] [StarRing E] [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (P : HeightOneSpectrum (𝓞 E)) (q : ℕ) (ι : E →+* k) (ϖ : kˣ), IsCompl P q ι ϖ → GlobalTheory.IndefiniteRowSideFullHecke.FramePositiveSum.IsUnif ϖ → (∀ a, valuation k (ι a) < 1 ↔ IntAt P (a / (q : E))) ∧ (∀ a, IntAt P a → (valuation k (ι a) < 1 ↔ redP P a = 0)) ∧ (∀ a, IntAt P a → (valuation k (ι a) = 1 ↔ IsUnit (redP P a))) ∧ (q : E) ≠ 0 ∧ ((q : ℕ) : 𝓞 E) ∈ P.asIdeal ∧ ((q : ℕ) : 𝓞 E) ∉ P.asIdeal ^ 2 ∧ resCard k = q ∧ ∀ (n : ℕ) (x : k), x ∈ 𝒪[k] → ∃! i : ℕ, i < q ^ n ∧ valuation k (x - (i : k)) ≤ valuation k ((ϖ : k) ^ n) := by
  first | exact @GlobalTheory.SymBridge.ComplRes.residues | exact GlobalTheory.SymBridge.ComplRes.residues | (intros; apply GlobalTheory.SymBridge.ComplRes.residues <;> assumption)
end
section
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
noncomputable section
namespace GlobalTheory.SymBridge.PhiAgreeProof
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
theorem phiAgree : ∀ (E K k : Type) [Field E] [NumberField E] [StarRing E] [Field K] [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (P : HeightOneSpectrum (𝓞 E)) (q : ℕ) (ι : E →+* k) (σ₀ : K →+* ℂ) (ψ₀ : AddChar (𝓞 E ⧸ P.asIdeal) K) (χ : ℕ → (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ) (s κ : ℕ) (S : SymData k s κ), Comparison₂ P q ι σ₀ ψ₀ χ S → PhiAgree P q ι σ₀ ψ₀ χ S := by
  intro E K k _ _ _ _ _ _ _ _ P q ι σ₀ ψ₀ χ s κ S hT
  intro τ j c h n' c' n c₂ hn' hn hc' hc₂ e' e ho' ho x
  have hent := GlobalTheory.T.completionChain_lattice_entries_agree E K k P q ι σ₀ ψ₀ χ s κ S hT τ j c h n' c' n c₂ hn' hn hc' hc₂ e' e ho' ho x
  subst c' c₂
  obtain ⟨hres1, hres2, hres3, hq0, -, -, -, -⟩ := GlobalTheory.T.residues_of_completionAtPrimeWithUniformizer E k P q ι S.ϖ hT.compl S.unif
  have hint : ∀ a : E, ι a ∈ 𝒪[k] ↔ IntAt P a := hT.compl.int
  have hNc : n + c = κ + s + 1 + j * τ + τ := by subst hn; rw [← h]; ring
  set M := LocE.entB q κ (c + 1) n' c n (fun i => i + 1) (fun i => i + 1) x with hM
  set G : Matrix (Ix (Fin κ ⊕ Fin (s + 1)) (Fin τ) j) (Ix (Fin κ ⊕ Fin (s + 1)) (Fin τ) j) k :=
    Matrix.of fun a b => ι (M (zPos a) (zPos b)) with hG
  set Y : Matrix (Ix (Fin κ ⊕ Fin (s + 1)) (Fin τ) j ⊕ Fin τ) (Ix (Fin κ ⊕ Fin (s + 1)) (Fin τ) j) k :=
    (Matrix.of fun (a : Ix (Fin κ ⊕ Fin (s + 1)) (Fin τ) (j + 1)) (b : Ix (Fin κ ⊕ Fin (s + 1)) (Fin τ) j) => ι (M (zPos a) (zPos b))).submatrix
      (ixSucc _ _ j) id with hY
  have hL : (S.T (Fin τ)).Phi j c h (toLoc ι e e' x) =
      (S.P.iter (Fin τ) S.μ S.tame j).Phi (Fin τ) (S.μ (j + 1)) Y := by
    show (S.P.iter (Fin τ) S.μ S.tame j).Phi (Fin τ) (S.μ (j + 1))
      (((typeFrame S.ϖ (stdOrd (Fin κ) (Fin τ) (j + 1) c (by omega))).coords
        (typeFrame S.ϖ (stdOrd (Fin κ) (Fin τ) j (c + 1) (by omega))) (toLoc ι e e' x)).submatrix (ixSucc _ _ j) id) = _
    congr 2
    ext a b
    exact hent a b
  have hY1 : Y.toRows₁ = G := by
    ext a b; simp only [hY, hG, Matrix.toRows₁, Matrix.submatrix_apply, Matrix.of_apply, id, zPos_ixSucc_inl]
  have hY2 : ∀ u b, Y.toRows₂ u b = ι (M (κ + s + 1 + j * τ + u.val) (zPos b)) := by
    intro u b; rfl
  rw [hL]
  unfold LocE.PhiGS
  dsimp only
  rw [show j + 1 - 1 = j by omega]
  rw [← hM]
  have hzb : ∀ a : Ix (Fin κ ⊕ Fin (s + 1)) (Fin τ) j, zPos a < κ + s + 1 + j * τ := fun a => by
    obtain ⟨eqv, he⟩ := zPos_equiv κ (s + 1) τ j; rw [← he]; exact (eqv a).2
  have hzs : ∀ p, p < κ + s + 1 + j * τ → ∃ a : Ix (Fin κ ⊕ Fin (s + 1)) (Fin τ) j, zPos a = p := fun p hp => by
    obtain ⟨eqv, he⟩ := zPos_equiv κ (s + 1) τ j; exact ⟨eqv.symm ⟨p, hp⟩, by rw [← he]; simp⟩
  have hdetG : G.det = ι (Matrix.of fun p p' : Fin (κ + s + 1 + j * τ) => M p p').det := det_zPos ι κ (s + 1) τ j M
  have hpat := GlobalTheory.T.symmetricLevelChain_pattern_iterated k s κ S (Fin τ) j
  have htr : (∀ a b : Ix (Fin κ ⊕ Fin (s + 1)) (Fin τ) j, IntAt P (M (zPos a) (zPos b))) → ∀ a b : Ix (Fin κ ⊕ Fin (s + 1)) (Fin τ) j,
      (valuation k (G a b - (1 : Matrix _ _ k) a b) < 1 ↔ redP P (M (zPos a) (zPos b)) = if a = b then 1 else 0) := by
    intro hI a b
    have hI1 : IntAt P (if a = b then (1 : E) else 0) := by split_ifs; exacts [intAt_one' P, intAt_zero' P]
    have e1 : G a b - (1 : Matrix _ _ k) a b = ι (M (zPos a) (zPos b) - if a = b then 1 else 0) := by
      simp only [hG, Matrix.of_apply, Matrix.one_apply, map_sub]; split_ifs <;> simp
    rw [e1, hres2 _ (intAt_sub' (hI a b) hI1), redP_eq_iff' (hI a b) hI1]
    split_ifs <;> simp [reduction_one', redP_zero']
  split_ifs with hcond
  · obtain ⟨c1, c2, c3, c4⟩ := hcond
    have hI : ∀ a b : Ix (Fin κ ⊕ Fin (s + 1)) (Fin τ) j, IntAt P (M (zPos a) (zPos b)) := fun a b => c1 _ _ (by have := hzb a; omega) (hzb b)
    have hGint : IntM G := fun a b => (hint _).2 (hI a b)
    have hmax : MaxM Y.toRows₂ := fun u b => by
      rw [hY2, hres1]; exact c2 _ _ (by omega) (by have := u.2; omega) (hzb b)
    have hpatG : ∀ a b, ¬ FreeIx S.ρ a b → valuation k (G a b - (1 : Matrix _ _ k) a b) < 1 := by
      intro a b hab
      rw [htr hI]
      exact ((places_iff_pattern (𝓞 E ⧸ P.asIdeal) κ S.ρ s τ j (fun p p' => redP P (M p p'))).2 ⟨c3, c4⟩) a b hab
    have hIdet : IntAt P (Matrix.of fun p p' : Fin (κ + s + 1 + j * τ) => M p p').det :=
      (hint _).1 (hdetG ▸ det_mem_of_intM hGint)
    by_cases hu : IsUnit (redP P (Matrix.of fun p p' : Fin (κ + s + 1 + j * τ) => M p p').det)
    · obtain ⟨g, hgKO, hgv⟩ := exists_KO_of_det hGint (by rw [hdetG]; exact (hres3 _ hIdet).2 hu)
      have hgJ : g ∈ (S.P.iter (Fin τ) S.μ S.tame j).J :=
        (hpat g).2 ⟨hgKO, fun a b hab => by rw [hgv]; exact hpatG a b hab⟩
      rw [TypeDatum.Phi_of_mem _ _ ⟨g, hgJ⟩ (by rw [hY1]; exact hgv) hmax]
      obtain ⟨g₀, D, hg₀, hD, hlam⟩ := GlobalTheory.T.iteratedDepthOneLevel_character_closed_form k (Fin κ ⊕ Fin (s + 1)) (Fin τ) S.P S.μ S.tame j ⟨g, hgJ⟩
      rw [hlam]
      have hl0 := symmetricLevelCharacter_rationalPoint_eq_residue E K k P q ι σ₀ ψ₀ χ s κ S hT M (fun p p' hp hp' => c1 p p' (by omega) (by omega)) g₀ (by
        rw [hg₀]; ext a b
        rcases a with a | a <;> rcases b with b | b <;> simp [hgv, hG, zPos, GlobalTheory.IndefiniteRowSideFullHecke.FramePositiveSum.framePos])
      have hDi : ∀ i : Fin j, ((S.μ (i.val + 1) (Matrix.GeneralLinearGroup.det (D i)) : ℂˣ) : ℂ) =
          σ₀ (LocE.unitV (χ i) (Matrix.of fun u u' : Fin τ =>
            M (κ + s + 1 + i.val * τ + u.val) (κ + s + 1 + i.val * τ + u'.val)).det) := by
        intro i
        have hDv : (D i).val = ι.mapMatrix (Matrix.of fun u u' : Fin τ =>
            M (κ + s + 1 + i.val * τ + u.val) (κ + s + 1 + i.val * τ + u'.val)) := by
          rw [(hD i).2]; ext u u'
          simp only [Ix.diagonalBlockOfMatrix, Matrix.submatrix_apply, hgv, hG, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
          rfl
        have hdv : ((Matrix.GeneralLinearGroup.det (D i) : kˣ) : k) = ι (Matrix.of fun u u' : Fin τ =>
            M (κ + s + 1 + i.val * τ + u.val) (κ + s + 1 + i.val * τ + u'.val)).det := by
          rw [Matrix.GeneralLinearGroup.val_det_apply, hDv, RingHom.map_det]
        have hv1 := valuation_det_of_mem_KO (hD i).1
        rw [hdv] at hv1
        have hIi : IntAt P (Matrix.of fun u u' : Fin τ =>
            M (κ + s + 1 + i.val * τ + u.val) (κ + s + 1 + i.val * τ + u'.val)).det :=
          (hint _).1 (by rw [Valuation.mem_integer_iff, hv1])
        exact hT.chi i _ _ hIi ((hres3 _ hIi).1 hv1) hdv
      have hdg : ((Matrix.GeneralLinearGroup.det g : kˣ) : k) =
          ι (Matrix.of fun p p' : Fin (κ + s + 1 + j * τ) => M p p').det := by
        rw [Matrix.GeneralLinearGroup.val_det_apply, hgv, hdetG]
      have hmu := hT.chi j _ _ hIdet hu hdg
      unfold LocE.lamGvS
      simp only [Units.val_mul, Units.coe_prod, Units.val_inv_eq_inv_val, map_mul, map_inv₀, map_prod]
      rw [hl0, hmu, ← Fin.prod_univ_eq_prod_range]
      congr 2
      exact Finset.prod_congr rfl fun i _ => hDi i
    · have h0 : LocE.unitV (χ j) (Matrix.of fun p p' : Fin (κ + s + 1 + j * τ) => M p p').det = 0 := by
        unfold LocE.unitV; rw [dif_neg hu]
      rw [h0, _root_.inv_zero, mul_zero, map_zero]
      by_contra hne
      obtain ⟨⟨g, hgJ, hgv⟩, -⟩ := (TypeDatum.Phi_ne_zero_iff _ _).1 hne
      rw [hY1] at hgv
      have hv := valuation_det_of_mem_KO ((S.P.iter (Fin τ) S.μ S.tame j).le_KO hgJ)
      rw [Matrix.GeneralLinearGroup.val_det_apply, hgv, hdetG] at hv
      exact hu ((hres3 _ hIdet).1 hv)
  · rw [map_zero]
    by_contra hne
    obtain ⟨⟨g, hgJ, hgv⟩, hmax⟩ := (TypeDatum.Phi_ne_zero_iff _ _).1 hne
    rw [hY1] at hgv
    obtain ⟨hgKO, hgpat⟩ := (hpat g).1 hgJ
    have hGint : IntM G := hgv ▸ intM_of_mem_KO hgKO
    have hI : ∀ a b : Ix (Fin κ ⊕ Fin (s + 1)) (Fin τ) j, IntAt P (M (zPos a) (zPos b)) := fun a b => (hint _).1 (hGint a b)
    have hbot : ∀ (u : Fin τ) (b : Ix (Fin κ ⊕ Fin (s + 1)) (Fin τ) j), IntAt P (M (κ + s + 1 + j * τ + u.val) (zPos b) / q) :=
      fun u b => (hres1 _).1 (by rw [← hY2]; exact hmax u b)
    apply hcond
    refine ⟨?_, ?_, ?_⟩
    · intro p p' hp hp'
      obtain ⟨b, rfl⟩ := hzs p' hp'
      by_cases hpa : p < κ + s + 1 + j * τ
      · obtain ⟨a, rfl⟩ := hzs p hpa; exact hI a b
      · obtain ⟨u, hu⟩ : ∃ u : Fin τ, p = κ + s + 1 + j * τ + u.val :=
          ⟨⟨p - (κ + s + 1 + j * τ), by omega⟩, by simp only; omega⟩
        subst hu
        have := (hbot u b).mul (intAt_natCast' P q)
        rwa [div_mul_cancel₀ _ hq0] at this
    · intro p p' hp hp2 hp'
      obtain ⟨b, rfl⟩ := hzs p' hp'
      obtain ⟨u, hu⟩ : ∃ u : Fin τ, p = κ + s + 1 + j * τ + u.val :=
        ⟨⟨p - (κ + s + 1 + j * τ), by omega⟩, by simp only; omega⟩
      subst hu; exact hbot u b
    · exact (places_iff_pattern (𝓞 E ⧸ P.asIdeal) κ S.ρ s τ j (fun p p' => redP P (M p p'))).1
        (fun a b hab => (htr hI a b).1 (by have := hgpat a b hab; rwa [hgv] at this))
end GlobalTheory.SymBridge.PhiAgreeProof
end
end
section
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.symLevelTestFunctions_agree_rationalPoints : ∀ (E K k : Type) [Field E] [NumberField E] [StarRing E] [Field K] [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (P : HeightOneSpectrum (𝓞 E)) (q : ℕ) (ι : E →+* k) (σ₀ : K →+* ℂ) (ψ₀ : AddChar (𝓞 E ⧸ P.asIdeal) K) (χ : ℕ → (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ) (s κ : ℕ) (S : SymData k s κ), Comparison₂ P q ι σ₀ ψ₀ χ S → PhiAgree P q ι σ₀ ψ₀ χ S := by
  first | exact @GlobalTheory.SymBridge.PhiAgreeProof.phiAgree | exact GlobalTheory.SymBridge.PhiAgreeProof.phiAgree | (intros; apply GlobalTheory.SymBridge.PhiAgreeProof.phiAgree <;> assumption)
end
section
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
noncomputable section
namespace GlobalTheory.SymBridge
open PsiStep
theorem psiAgree_of_atType : ∀ (X : Fields) (Pr : Primes X) (R : Ranks) (Ch : Chars X Pr R.m) (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) (S₀ : Set ℕ) (mu : Tup X.F X.E X.K S₀) (cst : LocCst X (rowSG Pr sel mu)) (σ₀ : X.K →+* ℂ) (P : rowSG Pr sel mu) (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (ι : X.E →+* k) (s : ℕ) (S : SymData k s R.k) [MeasurableSpace k] [BorelSpace k] (ν : Measure k), IsUnitVol ν → AtType Ch sel mu cst σ₀ P ι S → PsiAgree Ch sel mu cst σ₀ P ι S := by
  intro X Pr R Ch sel S₀ mu cst σ₀ P k _ _ _ _ ι s S _ _ ν _ hA e' e he' he
  have hc1 : cOf R s = 0 + 1 := by unfold cOf; rw [hA.steps]; omega
  have hc0 : cOf R (s + 1) = 0 := by unfold cOf; rw [hA.steps]; omega
  have hrS : R.rS = S.ρ := by
    have := S.odd
    unfold Ranks.rS; rw [hA.steps]; omega
  have hr : R.r = R.k + s + 1 := by unfold Ranks.r; rw [hA.steps]; omega
  let E' : XIx (Fin R.k) (Fin R.t) s ⊕ Fin (0 + 1) ≃ Fin (R.N s + cOf R s) :=
    (e'.sumCongr (finCongr hc1.symm)).trans finSumFinEquiv
  let E₁ : XIx (Fin R.k) (Fin R.t) (s + 1) ⊕ Fin 0 ≃ Fin (R.N (s + 1) + cOf R (s + 1)) :=
    (e.sumCongr (finCongr hc0.symm)).trans finSumFinEquiv
  have hE' : IsOrd (yPos xPos (R.N s)) E' := by
    rintro (a | a)
    · simp [E', yPos, he' a]
    · simp [E', yPos]
  have hE₁ : IsOrd (yPos xPos (R.N (s + 1))) E₁ := by
    rintro (a | a)
    · simp [E₁, yPos, he a]
    · exact a.elim0
  have hPhi := GlobalTheory.T.symLevelTestFunctions_agree_rationalPoints X.E X.K k P.1 (qOf P.1) ι σ₀ (psi0P Ch P.1) (chiP Ch P.1) s R.k S hA.tie
    R.t s 0 rfl (R.N s) (cOf R s) (R.N (s + 1)) (cOf R (s + 1)) rfl rfl hc1 hc0 E' E₁ hE' hE₁
  refine ⟨1, one_ne_zero, fun x₀ y' => ?_⟩
  have hmat : withCol (toLoc ι e e' x₀) (fun a => ι (y' (e a))) =
      toLoc ι E₁ E' (joinCol (c' := cOf R s) (c := cOf R (s + 1)) x₀ y') := by
    exact withCol_toLoc ι e e' hc1 hc0 x₀ y'
  rw [one_mul, Chain.Psi, om_one_one, hmat, hPhi, PsiAt, omPhi_one_one]
  unfold PhiAt
  rw [if_pos hA.mem, if_pos hA.sharp, hrS, hr]
end GlobalTheory.SymBridge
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
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
set_option maxHeartbeats 1000000
theorem solution : ∀ (X : Fields) (Pr : Primes X) (R : Ranks) (Ch : Chars X Pr R.m) (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) (S₀ : Set ℕ) (mu : Tup X.F X.E X.K S₀) (cst : LocCst X (rowSG Pr sel mu)) (σ₀ : X.K →+* ℂ) (P : rowSG Pr sel mu) (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (ι : X.E →+* k) (s : ℕ) (S : SymData k s R.k) [MeasurableSpace k] [BorelSpace k] (ν : Measure k), IsUnitVol ν → AtType Ch sel mu cst σ₀ P ι S → PsiAgree Ch sel mu cst σ₀ P ι S := by
  first | exact @GlobalTheory.SymBridge.psiAgree_of_atType | exact GlobalTheory.SymBridge.psiAgree_of_atType | (intros; apply GlobalTheory.SymBridge.psiAgree_of_atType <;> assumption)
