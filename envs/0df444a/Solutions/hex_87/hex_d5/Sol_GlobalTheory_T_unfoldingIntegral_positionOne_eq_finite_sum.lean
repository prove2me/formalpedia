-- Prove2me | solution 1 for GlobalTheory.T.unfoldingIntegral_positionOne_eq_finite_sum
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:41:38.567565+00:00
-- url     : https://prove2.me/submissions/9345252c-1b68-48e8-b5ab-dbd9786b6d5f

import Mathlib
import Definitions.hex_c9.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnfoldingIntegralPositionOneEqFiniteSum
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PhiTopAgree
import Definitions.hex_0a.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ResiduesOfCompletionAtPrimeWithUniformizer
import Definitions.hex_e8.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnfoldingIntegralEqFiniteSumOverNumberField
import Definitions.hex_5b.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegralPeriodicCompactSupportEqFiniteSum
import Definitions.hex_4c.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnfoldingIntegralPositionOneEqFiniteSumStatement
import Theorems.hex_4b.hex_d1.Thm_GlobalTheory_PeriodicIntegral_integral_eq_sum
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
import Theorems.hex_08.hex_c7.Thm_GlobalTheory_UnfoldSum_affPt_add
import Theorems.hex_c6.hex_1d.Thm_GlobalTheory_UnfoldSum_affPt_free
import Theorems.hex_8c.hex_b6.Thm_GlobalTheory_UnfoldSum_ch_add
import Theorems.hex_52.hex_5b.Thm_GlobalTheory_UnfoldSum_ch_eq
import Theorems.hex_3a.hex_f6.Thm_GlobalTheory_UnfoldSum_ch_freeMat_int
import Theorems.hex_34.hex_9b.Thm_GlobalTheory_UnfoldSum_unfoldingAffineLinearMap_apply_single
import Theorems.hex_21.hex_fe.Thm_GlobalTheory_UnfoldSumBd_val_pow_le
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
noncomputable section
namespace GlobalTheory.SymBridge.ComplRes
variable {E k : Type} [Field E] [NumberField E] [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {P : HeightOneSpectrum (𝓞 E)} {q : ℕ} {ι : E →+* k} {ϖ : kˣ}
theorem residue_eq_zero_iff' (y : 𝒪[k]) : IsLocalRing.residue 𝒪[k] y = 0 ↔ valuation k (y : k) < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    (Valuation.integer.integers (valuation k)).isUnit_iff_valuation_eq_one]
  constructor
  · intro h; exact lt_of_le_of_ne y.2 h
  · intro h; exact ne_of_lt h
end GlobalTheory.SymBridge.ComplRes
end
end
section
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
noncomputable section
namespace GlobalTheory.SymBridge.ComplRes
variable {E k : Type} [Field E] [NumberField E] [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {P : HeightOneSpectrum (𝓞 E)} {q : ℕ} {ι : E →+* k} {ϖ : kˣ}
theorem coe_nat' (n : ℕ) : (((n : ℕ) : 𝓞 E) : E) = (n : E) := by simp
end GlobalTheory.SymBridge.ComplRes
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
noncomputable section
namespace GlobalTheory.UnfoldSum
section Coord
variable {E k : Type} [Field E] [Field k] (ι : E →+* k)
variable {U U' : Type} [Fintype U] [DecidableEq U] [Fintype U'] [DecidableEq U'] {c n n' : ℕ}
  {d : U ≃ Fin n} {d' : U' ≃ Fin n'} {e : U ⊕ Fin c ≃ Fin (n + c)} {e' : U' ⊕ Fin (c + 1) ≃ Fin (n' + (c + 1))}
end Coord
end GlobalTheory.UnfoldSum
end
end
section
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
noncomputable section
namespace GlobalTheory.UnfoldSum
section Coord
variable {E k : Type} [Field E] [Field k] (ι : E →+* k)
variable {U U' : Type} [Fintype U] [DecidableEq U] [Fintype U'] [DecidableEq U'] {c n n' : ℕ}
  {d : U ≃ Fin n} {d' : U' ≃ Fin n'} {e : U ⊕ Fin c ≃ Fin (n + c)} {e' : U' ⊕ Fin (c + 1) ≃ Fin (n' + (c + 1))}
end Coord
end GlobalTheory.UnfoldSum
end
end
section
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
noncomputable section
namespace GlobalTheory.UnfoldSum
section Coord
variable {E k : Type} [Field E] [Field k] (ι : E →+* k)
variable {U U' : Type} [Fintype U] [DecidableEq U] [Fintype U'] [DecidableEq U'] {c n n' : ℕ}
  {d : U ≃ Fin n} {d' : U' ≃ Fin n'} {e : U ⊕ Fin c ≃ Fin (n + c)} {e' : U' ⊕ Fin (c + 1) ≃ Fin (n' + (c + 1))}
end Coord
end GlobalTheory.UnfoldSum
end
end
section
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
noncomputable section
namespace GlobalTheory.UnfoldSum
section Coord
variable {E k : Type} [Field E] [Field k] (ι : E →+* k)
variable {U U' : Type} [Fintype U] [DecidableEq U] [Fintype U'] [DecidableEq U'] {c n n' : ℕ}
  {d : U ≃ Fin n} {d' : U' ≃ Fin n'} {e : U ⊕ Fin c ≃ Fin (n + c)} {e' : U' ⊕ Fin (c + 1) ≃ Fin (n' + (c + 1))}
end Coord
end GlobalTheory.UnfoldSum
end
end
section
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
noncomputable section
namespace GlobalTheory.UnfoldSum
section Coord
variable {E k : Type} [Field E] [Field k] (ι : E →+* k)
variable {U U' : Type} [Fintype U] [DecidableEq U] [Fintype U'] [DecidableEq U'] {c n n' : ℕ}
  {d : U ≃ Fin n} {d' : U' ≃ Fin n'} {e : U ⊕ Fin c ≃ Fin (n + c)} {e' : U' ⊕ Fin (c + 1) ≃ Fin (n' + (c + 1))}
end Coord
end GlobalTheory.UnfoldSum
end
end
section
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
noncomputable section
namespace GlobalTheory.UnfoldSum
section Coord2
variable {E k : Type} [Field E] [Field k] (ι : E →+* k)
variable {U U' : Type} [Fintype U] [DecidableEq U] [Fintype U'] [DecidableEq U'] {c n n' : ℕ}
  {d : U ≃ Fin n} {d' : U' ≃ Fin n'} {e : U ⊕ Fin c ≃ Fin (n + c)} {e' : U' ⊕ Fin (c + 1) ≃ Fin (n' + (c + 1))}
theorem affPt_eq (hc : 1 ≤ c) (he : IsOrd (yPos (fun a => (d a).val) n) e)
    (he' : IsOrd (yPos (fun a => (d' a).val) n') e') (x₀ : (Fin n' → E) →ₗ[E] (Fin n → E))
    (t : Loc.FC n' (c + 1) n c → E) :
    affPt 1 (toLoc ι d d' x₀) (fun rs => ι (t (freeEquiv hc he he' rs))) = toLoc ι e e' (Loc.xx1 x₀ t) := by
  classical
  ext r s
  have hF := free_iff hc he he' (r, s)
  simp only [toLoc, unfoldingAffineLinearMap_apply_single]
  by_cases h : Free 1 (r, s)
  · have hf := hF.1 h
    rw [dif_pos hf]
    simp only [affPt, Matrix.add_apply, Matrix.of_apply, dif_pos h]
    have hb : basePt c (toLoc ι d d' x₀) r s = 0 := by
      rcases r with r | l <;> rcases s with s | i
      · simp [Free] at h
      · simp [basePt]
      · simp [Free] at h
      · simp only [Free] at h
        simp [basePt, Fin.val_eq_val, h.ne]
    rw [hb, zero_add]; rfl
  · have hf : ¬ Loc.IsFree n' n c (e r).val (e' s).val := fun h' => h (hF.2 h')
    rw [dif_neg hf]
    simp only [affPt, Matrix.add_apply, Matrix.of_apply, dif_neg h, add_zero]
    rcases r with r | l <;> rcases s with s | i
    · have hs : (e' (.inl s)).val < n' := by rw [ord_inl' he']; exact (d' s).2
      have hl : (e (.inl r)).val < n := by rw [ord_inl he]; exact (d r).2
      rw [dif_pos hs, dif_pos hl]
      have h1 : (⟨(e (.inl r)).val, hl⟩ : Fin n) = d r := Fin.ext (ord_inl he r)
      have h2 : (⟨(e' (.inl s)).val, hs⟩ : Fin n') = d' s := Fin.ext (ord_inl' he' s)
      rw [h1, h2]
      simp [basePt, LinearMap.toMatrix'_apply, toLoc]
    · have hs : ¬ (e' (.inr i)).val < n' := by rw [ord_inr' he']; omega
      have hl : (e (.inl r)).val < n := by rw [ord_inl he]; exact (d r).2
      rw [dif_neg hs, if_neg (by rw [ord_inr' he']; omega)]
      simp [basePt]
    · have hs : (e' (.inl s)).val < n' := by rw [ord_inl' he']; exact (d' s).2
      have hl : ¬ (e (.inr l)).val < n := by rw [ord_inr he]; omega
      rw [dif_pos hs, dif_neg hl]
      simp [basePt]
    · have hs : ¬ (e' (.inr i)).val < n' := by rw [ord_inr' he']; omega
      rw [dif_neg hs]
      simp only [ord_inr he, ord_inr' he', basePt]
      simp [Fin.val_eq_val]
end Coord2
end GlobalTheory.UnfoldSum
end
end
section
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData
noncomputable section
namespace GlobalTheory.UnfoldSumBd
open GlobalTheory.SymChain GlobalTheory.SymBridge GlobalTheory.UnfoldSum
theorem val_inv_pow_le {k : Type} [Field k] [ValuativeRel k] (ϖ : kˣ) (hv : valuation k (ϖ : k) < 1)
    {N A : ℕ} (h : N ≤ A) :
    valuation k (((ϖ ^ N)⁻¹ : kˣ) : k) ≤ valuation k (((ϖ ^ A)⁻¹ : kˣ) : k) := by
  have e : (((ϖ ^ N)⁻¹ : kˣ) : k) = (ϖ : k) ^ (A - N) * (((ϖ ^ A)⁻¹ : kˣ) : k) := by
    simp only [Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
    have h0 : (ϖ : k) ≠ 0 := ϖ.ne_zero
    rw [show A = (A - N) + N from (Nat.sub_add_cancel h).symm, pow_add]
    simp only [Nat.add_sub_cancel]
    field_simp
  rw [e, map_mul, map_pow]
  exact mul_le_of_le_one_left zero_le' (pow_le_one' hv.le _)
end GlobalTheory.UnfoldSumBd
end
end
section
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData
noncomputable section
namespace GlobalTheory.UnfoldSumBd
open GlobalTheory.SymChain GlobalTheory.SymBridge GlobalTheory.UnfoldSum
theorem sumAgreeBd : ∀ (E K k : Type) [Field E] [NumberField E] [StarRing E] [Field K]
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [MeasurableSpace k] [BorelSpace k]
    (P : HeightOneSpectrum (𝓞 E)) (q : ℕ) (ι : E →+* k) (ϖ : kˣ) (σ₀ : K →+* ℂ) (ψ : AddChar k Circle) (ν : Measure k)
    (psi : E → K) (N : ℕ),
    GlobalTheory.SymBridge.IsCompl P q ι ϖ → GlobalTheory.IndefiniteRowSideFullHecke.FramePositiveSum.IsUnif ϖ → HasConductor ψ 1 → IsUnitVol ν →
    (∀ a, IntAt P ((q : E) ^ N * a) → (ψ (ι a) : ℂ) = σ₀ (psi a)) →
    ∀ (U' U : Type) [Fintype U'] [DecidableEq U'] [Fintype U] [DecidableEq U] (c n' c' n c₂ A B : ℕ),
      1 ≤ c → c' = c + 1 → c₂ = c → N ≤ A → N ≤ B →
    ∀ (d' : U' ≃ Fin n') (d : U ≃ Fin n) (e' : U' ⊕ Fin (c + 1) ≃ Fin (n' + c')) (e : U ⊕ Fin c ≃ Fin (n + c₂)),
      GlobalTheory.SymBridge.IsOrd (GlobalTheory.SymBridge.yPos (fun a => (d' a).val) n') e' →
      GlobalTheory.SymBridge.IsOrd (GlobalTheory.SymBridge.yPos (fun a => (d a).val) n) e →
    ∀ (Φ : Matrix (U ⊕ Fin c) (U' ⊕ Fin (c + 1)) k → ℂ) (ΦE : Loc.SF E K (n' + c') (n + c₂)) (C : ℂ),
      (∀ x, Φ (GlobalTheory.SymBridge.toLoc ι e e' x) = C * σ₀ (ΦE x)) →
      (∀ x, Φ x ≠ 0 → ∀ r s, valuation k (x r s) ≤ valuation k (((ϖ ^ N)⁻¹ : kˣ) : k)) →
      (∀ x y, (∀ r s, valuation k (y r s) ≤ valuation k ((ϖ : k) ^ N)) → Φ (x + y) = Φ x) →
      ∀ x₀, opE ψ ν 1 Φ (GlobalTheory.SymBridge.toLoc ι d d' x₀) =
        C * σ₀ (Loc.E1 (n' := n') (c' := c') (n := n) (c := c₂) psi (LocE.valsQ E q A B) (((q : K) ^ B)⁻¹) ΦE x₀) := by
  intro E K k _ _ _ _ _ _ _ _ _ _ P q ι ϖ σ₀ ψ ν psi N hC hU hψ hν hpsi U' U _ _ _ _ c n' c' n c₂ A B hc hc' hc₂ hA hB
    d' d e' e hoe' hoe Φ ΦE C hΦ hsupp hper x₀
  subst c' c₂
  classical
  have hq : ι (q : E) = (ϖ : k) := hC.unif.symm
  obtain ⟨-, -, -, -, -, -, hres, hrep⟩ := GlobalTheory.SymBridge.ComplRes.residues E k P q ι ϖ hC hU
  have hv : valuation k (ϖ : k) < 1 := (hU ϖ).2 le_rfl
  have hψ1 : ∀ b : k, valuation k b ≤ 1 → ψ b = 1 := fun b hb =>
    (hψ 1).2 le_rfl b (by simpa using hb)
  have hA0 : ((ϖ : k) ^ A) ≠ 0 := pow_ne_zero _ ϖ.ne_zero
  have hinv : (((ϖ ^ A)⁻¹ : kˣ) : k) = ((ϖ : k) ^ A)⁻¹ := by
    rw [Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
  have hιv : ∀ i : ℕ, ι ((i : E) / (q : E) ^ A) = (i : k) * ((ϖ : k) ^ A)⁻¹ := fun i => by
    rw [map_div₀, map_pow, map_natCast, hq, div_eq_mul_inv]
  set T : Finset k := (LocE.valsQ E q A B).image ι with hTdef
  have hmemT : ∀ t, t ∈ T ↔ ∃ i : ℕ, i < q ^ (A + B) ∧ (i : k) * ((ϖ : k) ^ A)⁻¹ = t := fun t => by
    simp only [hTdef, LocE.valsQ, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨i, hi, (hιv i).symm⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨_, ⟨i, hi, rfl⟩, hιv i⟩
  have hnat : ∀ i : ℕ, valuation k (i : k) ≤ 1 := fun i => by
    rw [← Valuation.mem_integer_iff]; exact natCast_mem _ i
  have hT1 : ∀ t ∈ T, valuation k t ≤ valuation k (((ϖ ^ A)⁻¹ : kˣ) : k) := by
    intro t ht
    obtain ⟨i, -, rfl⟩ := (hmemT t).1 ht
    rw [hinv, map_mul]
    exact mul_le_of_le_one_left zero_le' (hnat i)
  have hT2 : ∀ x : k, valuation k x ≤ valuation k (((ϖ ^ A)⁻¹ : kˣ) : k) →
      ∃! t, t ∈ T ∧ valuation k (x - t) ≤ valuation k ((ϖ : k) ^ B) := by
    intro x hx
    have hz : x * (ϖ : k) ^ A ∈ 𝒪[k] := by
      rw [Valuation.mem_integer_iff, map_mul]
      calc valuation k x * valuation k ((ϖ : k) ^ A)
          ≤ valuation k (((ϖ : k) ^ A)⁻¹) * valuation k ((ϖ : k) ^ A) := by
            rw [← hinv]; gcongr
        _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hA0, map_one]
    obtain ⟨i, ⟨hi, hzi⟩, huniq⟩ := hrep (A + B) _ hz
    have key : ∀ j : ℕ, valuation k (x - (j : k) * ((ϖ : k) ^ A)⁻¹) ≤ valuation k ((ϖ : k) ^ B) ↔
        valuation k (x * (ϖ : k) ^ A - (j : k)) ≤ valuation k ((ϖ : k) ^ (A + B)) := fun j => by
      have e1 : x * (ϖ : k) ^ A - (j : k) = (x - (j : k) * ((ϖ : k) ^ A)⁻¹) * (ϖ : k) ^ A := by
        field_simp
      rw [e1, pow_add, mul_comm ((ϖ : k) ^ A) ((ϖ : k) ^ B), map_mul, map_mul (valuation k) ((ϖ : k) ^ B)]
      have : valuation k ((ϖ : k) ^ A) ≠ 0 := by simpa using hA0
      exact (mul_le_mul_iff_of_pos_right (zero_lt_iff.2 this)).symm
    refine ⟨(i : k) * ((ϖ : k) ^ A)⁻¹, ⟨(hmemT _).2 ⟨i, hi, rfl⟩, (key i).2 hzi⟩, ?_⟩
    rintro t ⟨ht, htx⟩
    obtain ⟨j, hj, rfl⟩ := (hmemT t).1 ht
    rw [huniq j ⟨hj, (key j).1 htx⟩]
  set X₀ := toLoc ι d d' x₀ with hX₀
  let F : ({rs : (U ⊕ Fin c) × (U' ⊕ Fin (c + 1)) // Free 1 rs} → k) → ℂ :=
    fun u => Φ (affPt 1 X₀ u) * (ψ (-ch (affPt 1 X₀ u)) : ℂ)
  have hF1 : ∀ u, F u ≠ 0 → ∀ i, valuation k (u i) ≤ valuation k (((ϖ ^ A)⁻¹ : kˣ) : k) := by
    intro u hu i
    have h1 : Φ (affPt 1 X₀ u) ≠ 0 := left_ne_zero_of_mul hu
    have := hsupp _ h1 i.1.1 i.1.2
    rw [affPt_free] at this
    exact this.trans (val_inv_pow_le ϖ hv hA)
  have hF2 : ∀ u y, (∀ i, valuation k (y i) ≤ valuation k ((ϖ : k) ^ B)) → F (u + y) = F u := by
    intro u y hy
    simp only [F, affPt_add, ch_add]
    have hy' : ∀ r s, valuation k (freeMat y r s) ≤ valuation k ((ϖ : k) ^ N) := by
      intro r s
      simp only [freeMat, Matrix.of_apply]
      split_ifs with h
      · exact (hy _).trans (val_pow_le ϖ hv hB)
      · rw [map_zero]; exact zero_le'
    rw [hper _ _ hy']
    congr 1
    rw [neg_add, AddChar.map_add_eq_mul, hψ1 (-ch (freeMat y)) (by rw [Valuation.map_neg]; exact ch_freeMat_int ϖ hv y hy), mul_one]
  have key := GlobalTheory.PeriodicIntegral.integral_eq_sum k ν hν ϖ hU A B T hT1 hT2 _ F hF1 hF2
  have hL : opE ψ ν 1 Φ X₀ = ∫ u, F u ∂(Measure.pi fun _ => ν) := rfl
  rw [hL, key]
  simp only [Loc.E1, map_mul, map_pow, map_inv₀, map_natCast, map_sum, hres]
  rw [Fintype.card_congr (freeEquiv hc hoe hoe'), mul_left_comm C]
  congr 1
  rw [Finset.mul_sum]
  symm
  refine Finset.sum_nbij (fun t rs => ι (t (freeEquiv hc hoe hoe' rs))) ?_ ?_ ?_ ?_
  · intro t ht
    rw [Fintype.mem_piFinset] at ht ⊢
    exact fun rs => Finset.mem_image_of_mem ι (ht _)
  · intro a _ b _ hab
    funext p
    have := congrFun hab ((freeEquiv hc hoe hoe').symm p)
    simp only [Equiv.apply_symm_apply] at this
    exact ι.injective this
  · intro u hu
    rw [Finset.mem_coe, Fintype.mem_piFinset] at hu
    choose g hg1 hg2 using fun a => Finset.mem_image.1 (hu a)
    refine ⟨fun p => g ((freeEquiv hc hoe hoe').symm p), ?_, funext fun rs => ?_⟩
    · rw [Finset.mem_coe, Fintype.mem_piFinset]
      exact fun p => hg1 _
    · simp only [Equiv.symm_apply_apply, hg2]
  · intro t _
    simp only [F]
    rw [affPt_eq ι hc hoe hoe' x₀ t, hΦ, ch_eq ι hoe hoe']
    set X := Loc.xx1 x₀ t
    rw [← mul_assoc]
    by_cases h0 : C * σ₀ (ΦE X) = 0
    · rw [h0, zero_mul, zero_mul]
    congr 1
    have hnz : Φ (toLoc ι e e' X) ≠ 0 := by rw [hΦ]; exact h0
    have hI := hsupp _ hnz
    have hint : ι ((q : E) ^ N * Loc.chArg X) ∈ 𝒪[k] := by
      rw [map_mul, map_pow, hq, ← ch_eq ι hoe hoe', ch, Finset.mul_sum]
      refine sum_mem fun i _ => ?_
      rw [Valuation.mem_integer_iff, map_mul]
      calc valuation k ((ϖ : k) ^ N) * valuation k (toLoc ι e e' X (Sum.inr i) (Sum.inr i.succ))
          ≤ valuation k ((ϖ : k) ^ N) * valuation k (((ϖ ^ N)⁻¹ : kˣ) : k) := by gcongr; exact hI _ _
        _ = 1 := by
          rw [← map_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
            mul_inv_cancel₀ (pow_ne_zero _ ϖ.ne_zero), map_one]
    have hIA : IntAt P ((q : E) ^ N * -Loc.chArg X) :=
      (hC.int _).1 (by rw [mul_neg, map_neg]; exact neg_mem hint)
    have h2 := hpsi _ hIA
    rw [← h2, map_neg]
end GlobalTheory.UnfoldSumBd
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
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData
set_option maxHeartbeats 1000000
theorem solution : ∀ (E K k : Type) [Field E] [NumberField E] [StarRing E] [Field K]
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [MeasurableSpace k] [BorelSpace k]
    (P : HeightOneSpectrum (𝓞 E)) (q : ℕ) (ι : E →+* k) (ϖ : kˣ) (σ₀ : K →+* ℂ) (ψ : AddChar k Circle) (ν : Measure k)
    (psi : E → K) (N : ℕ),
    GlobalTheory.SymBridge.IsCompl P q ι ϖ → GlobalTheory.IndefiniteRowSideFullHecke.FramePositiveSum.IsUnif ϖ → HasConductor ψ 1 → IsUnitVol ν →
    (∀ a, IntAt P ((q : E) ^ N * a) → (ψ (ι a) : ℂ) = σ₀ (psi a)) →
    ∀ (U' U : Type) [Fintype U'] [DecidableEq U'] [Fintype U] [DecidableEq U] (c n' c' n c₂ A B : ℕ),
      1 ≤ c → c' = c + 1 → c₂ = c → N ≤ A → N ≤ B →
    ∀ (d' : U' ≃ Fin n') (d : U ≃ Fin n) (e' : U' ⊕ Fin (c + 1) ≃ Fin (n' + c')) (e : U ⊕ Fin c ≃ Fin (n + c₂)),
      GlobalTheory.SymBridge.IsOrd (GlobalTheory.SymBridge.yPos (fun a => (d' a).val) n') e' →
      GlobalTheory.SymBridge.IsOrd (GlobalTheory.SymBridge.yPos (fun a => (d a).val) n) e →
    ∀ (Φ : Matrix (U ⊕ Fin c) (U' ⊕ Fin (c + 1)) k → ℂ) (ΦE : Loc.SF E K (n' + c') (n + c₂)) (C : ℂ),
      (∀ x, Φ (GlobalTheory.SymBridge.toLoc ι e e' x) = C * σ₀ (ΦE x)) →
      (∀ x, Φ x ≠ 0 → ∀ r s, valuation k (x r s) ≤ valuation k (((ϖ ^ N)⁻¹ : kˣ) : k)) →
      (∀ x y, (∀ r s, valuation k (y r s) ≤ valuation k ((ϖ : k) ^ N)) → Φ (x + y) = Φ x) →
      ∀ x₀, opE ψ ν 1 Φ (GlobalTheory.SymBridge.toLoc ι d d' x₀) =
        C * σ₀ (Loc.E1 (n' := n') (c' := c') (n := n) (c := c₂) psi (LocE.valsQ E q A B) (((q : K) ^ B)⁻¹) ΦE x₀) := by
  first | exact @GlobalTheory.UnfoldSumBd.sumAgreeBd | exact GlobalTheory.UnfoldSumBd.sumAgreeBd | (intros; apply GlobalTheory.UnfoldSumBd.sumAgreeBd <;> assumption)
