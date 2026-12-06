-- Prove2me | solution 1 for GlobalTheory.BranchNorm.lastMapNorm
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:24:25.893656+00:00
-- url     : https://prove2.me/submissions/92fea09d-2b25-4916-be5d-e4e9b51ddc5b

import Mathlib
import Definitions.hex_f6.hex_83.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FactorBounds
import Definitions.hex_fd.hex_ab.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeightedNormSquareRows
import Definitions.hex_cb.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_OrthogonalNormSquareSum
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_e8.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrthNormLogBoundIffOrthBound
import Definitions.hex_8b.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BranchingAdmissibleFacts
import Definitions.hex_96.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylLastZeroInclusion
import Definitions.hex_b8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPairingLastRowMonomialReadsCoefficient
import Definitions.hex_1f.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BranchingListCharacterProduct
import Definitions.hex_b5.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StatementWithTransposeOfBranching
import Definitions.hex_23.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ColAddGenRenameCastSucc
import Definitions.hex_48.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousCoeffBlockAct
import Definitions.hex_b2.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LastMapNorm
import Theorems.hex_b5.hex_5b.Thm_Formalism_GradedWeylDivisibility_hwNe
import Theorems.hex_a2.hex_03.Thm_Formalism_L2_DIV_pairingBExtremal_holds
import Theorems.hex_a7.hex_76.Thm_GlobalTheory_BrCompare_coefLast_ten
import Theorems.hex_bd.hex_18.Thm_GlobalTheory_BrCompare_exists_block
import Theorems.hex_d2.hex_b3.Thm_GlobalTheory_BrNormCompare_lastMapNorm_iff_brNorm
import Theorems.hex_52.hex_cc.Thm_GlobalTheory_BranchFormula_brStd_rhoK
import Theorems.hex_75.hex_11.Thm_GlobalTheory_BranchFormula_coefLast_eq_coeff
import Theorems.hex_d8.hex_0d.Thm_GlobalTheory_BranchFormula_projVV_coe
import Theorems.hex_a7.hex_31.Thm_GlobalTheory_BranchFormula_rename_snd_unit
import Theorems.hex_65.hex_40.Thm_GlobalTheory_BranchNorm_IsBlock_posDef
import Theorems.hex_7f.hex_30.Thm_GlobalTheory_BranchNorm_adjoint
import Theorems.hex_d8.hex_01.Thm_GlobalTheory_BranchNorm_cBr_ne
import Theorems.hex_16.hex_01.Thm_GlobalTheory_BranchNorm_exists_GL
import Theorems.hex_6e.hex_19.Thm_GlobalTheory_BranchNorm_fockB_pos
import Theorems.hex_e0.hex_3b.Thm_GlobalTheory_BranchNorm_kapBr_map
import Theorems.hex_23.hex_0e.Thm_GlobalTheory_BranchNorm_norm_le
import Theorems.hex_6d.hex_61.Thm_GlobalTheory_BranchNorm_pairK_pos
import Theorems.hex_c5.hex_db.Thm_GlobalTheory_BranchNorm_pairK_star
import Theorems.hex_28.hex_0f.Thm_GlobalTheory_BranchNorm_tr_hi
import Theorems.hex_bc.hex_54.Thm_GlobalTheory_BranchNorm_tr_rhoK
import Theorems.hex_4f.hex_66.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ScaledCoisometryNorms_sumGram_entries
import Theorems.hex_48.hex_e5.Thm_GlobalTheory_OrbitSpan_VV_eq_span_orbit
import Theorems.hex_65.hex_58.Thm_GlobalTheory_XiTopCoef_TopTerm_mul
import Theorems.hex_18.hex_d0.Thm_GlobalTheory_XiTopCoef_TopTerm_pow
import Theorems.hex_83.hex_e3.Thm_GlobalTheory_XiTopCoef_TopTerm_prod
import Theorems.hex_24.hex_6a.Thm_GlobalTheory_XiTopCoef_exp_eq
import Theorems.hex_a7.hex_b1.Thm_GlobalTheory_XiTopCoef_lp_zero
import Theorems.hex_6d.hex_c2.Thm_GlobalTheory_XiTopCoef_prod_shift
import Theorems.hex_c4.hex_6e.Thm_GlobalTheory_XiTopCoef_split_lp
import Theorems.hex_84.hex_86.Thm_GlobalTheory_XiTopCoef_weightedLeadingTerm_split_zMinor
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open MvPolynomial NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col GlobalTheory.IndefiniteRowSideFullHecke.InterlacingEquivariance GlobalTheory.BranchFormula
noncomputable section
namespace GlobalTheory.XiTopCoef
section Top
variable {σ A : Type} [CommRing A] (w : σ → ℕ)
variable {w}
end Top
end GlobalTheory.XiTopCoef
end
end
section
open MvPolynomial NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col GlobalTheory.IndefiniteRowSideFullHecke.InterlacingEquivariance GlobalTheory.BranchFormula
noncomputable section
namespace GlobalTheory.XiTopCoef
variable (K : Type) [Field K] {N n : ℕ} (hN : N = n + 1)
theorem coefLast_xi : ∀ (K : Type) [Field K] (N n : ℕ) (hN : N = n + 1) (lam : DomWeight N) (sg : DomWeight n), Br.Interlace hN lam sg → Br.SameShift lam sg → Br.coefLast (K := K) hN (Br.bExp hN (fun _ : Unit => lam) (fun _ : Unit => sg)) (rename (fun v : Fin N × Fin N => (((), v) : Unit × Fin N × Fin N)) (Br.xiBr K hN lam sg)) = rename (fun v : Fin n × Fin n => (((), v) : Unit × Fin n × Fin n)) (extremal K n sg) := by
  intro K _ N n hN lam sg hI hS
  have key := (TopTerm.prod (w := fun p : Unit × Fin n => p.2.val) Finset.univ fun i : Fin n =>
    ((TopTerm.C (lp K n (i.val + 1))).pow (Br.aBr hN lam sg i).toNat).mul
      ((weightedLeadingTerm_split_zMinor K hN i).pow (Br.bBr hN lam sg i).toNat)).1
  rw [coefLast_eq_coeff, Br.xiBr, map_prod, map_prod]
  simp only [map_mul, map_pow]
  have hsp : ∀ i : Fin n, _ := fun i : Fin n =>
    split_lp K hN (k := i.val + 1) i.2 (by have := i.2; omega) (by have := i.2; omega)
  simp only [hsp]
  refine Eq.trans (congrArg (fun e => coeff e _) ?_) (key.trans ?_)
  · ext ⟨u, s⟩
    simp [Br.bExp, Finsupp.finset_sum_apply, Finsupp.single_apply] <;> rfl
  · rw [Finset.prod_mul_distrib, prod_shift (lp K n) (lp_zero K) fun s => (Br.bBr hN lam sg s).toNat,
      ← Finset.prod_mul_distrib, extremal, Formalism.GradedWeylDivisibility.hw, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_add, exp_eq hN lam sg hI hS, map_pow, lp, dif_pos (show i.val + 1 ≤ n from i.2)]
end GlobalTheory.XiTopCoef
end
end
section
open MvPolynomial Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br
open scoped ComplexOrder Matrix
noncomputable section
namespace GlobalTheory.BranchNorm
section One
open Formalism.GradedWeylDivisibility GlobalTheory.BrCompare
variable {K : Type} [Field K] {n : ℕ}
variable {lam : DomWeight (n + 1)} {sg : DomWeight n}
theorem coefOne_xi (hI : Interlace rfl lam sg) (hS : SameShift lam sg) :
    coefOne K n (fun s => (bBr rfl lam sg s).toNat) (xiBr K rfl lam sg) = extremal K n sg := by
  have h := GlobalTheory.XiTopCoef.coefLast_xi K _ n rfl lam sg hI hS
  unfold coefOne
  exact (congrArg _ h).trans (GlobalTheory.BranchFormula.rename_snd_unit _)
end One
end GlobalTheory.BranchNorm
end
end
section
open MvPolynomial Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br
open scoped ComplexOrder Matrix
noncomputable section
namespace GlobalTheory.BranchNorm
section Bilinear
open GlobalTheory.BrCompare GlobalTheory.BranchFormula
variable {K : Type} [Field K] [CharZero K] {ι : Type} [Fintype ι] {n : ℕ}
  {lam : ι → DomWeight (n + 1)} {sg : ι → DomWeight n}
variable (hI : ∀ τ, Interlace rfl (lam τ) (sg τ)) (hS : ∀ τ, SameShift (lam τ) (sg τ))
include hI hS
theorem br_xi : brStd rfl lam sg (xiV K hI hS) = brConst rfl K lam sg • hiV K sg := by
  simp only [brStd, brStdP, LinearMap.comp_apply, LinearMap.smul_apply, Submodule.subtype_apply, xiV]
  rw [GlobalTheory.BrCompare.coefLast_ten, ← projVV_coe sg (hiV K sg)]
  congr 3
  funext τ
  exact coefOne_xi (hI τ) (hS τ)
end Bilinear
end GlobalTheory.BranchNorm
end
end
section
open MvPolynomial Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br
open scoped ComplexOrder Matrix
noncomputable section
namespace GlobalTheory.BranchNorm
section Bilinear
open GlobalTheory.BrCompare GlobalTheory.BranchFormula
variable {K : Type} [Field K] [CharZero K] {ι : Type} [Fintype ι] {n : ℕ}
  {lam : ι → DomWeight (n + 1)} {sg : ι → DomWeight n}
variable (hI : ∀ τ, Interlace rfl (lam τ) (sg τ)) (hS : ∀ τ, SameShift (lam τ) (sg τ))
include hI hS
theorem br_tr (y : VV K sg) : brStd rfl lam sg (tr K lam sg y) =
    ((∏ τ, ((cBr rfl (lam τ) (sg τ) : ℤ) : K)) * brConst rfl K lam sg) • y := by
  obtain ⟨y, hy⟩ := y
  have hy' := hy
  rw [GlobalTheory.OrbitSpan.VV_eq_span_orbit] at hy'
  induction hy' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, rfl⟩ := hx
    choose g' hg' using fun τ => exists_block (g τ) (one_ne_zero (α := K))
    change brStd rfl lam sg (tr K lam sg (rhoK sg g (hiV K sg))) = _ • rhoK sg g (hiV K sg)
    rw [tr_rhoK hI hS g g' hg', brStd_rhoK rfl hI hS g g' (fun _ => 1) hg', tr_hi hI hS, map_smul, br_xi]
    simp [smul_smul]
  | zero => change brStd rfl lam sg (tr K lam sg 0) = _ • 0; simp
  | add x z hx hz h1 h2 =>
    rw [← GlobalTheory.OrbitSpan.VV_eq_span_orbit] at hx hz
    change brStd rfl lam sg (tr K lam sg (⟨x, hx⟩ + ⟨z, hz⟩)) = _ • (⟨x, hx⟩ + ⟨z, hz⟩ : VV K sg)
    rw [map_add, map_add, h1, h2, smul_add]
  | smul a x hx h1 =>
    rw [← GlobalTheory.OrbitSpan.VV_eq_span_orbit] at hx
    change brStd rfl lam sg (tr K lam sg (a • ⟨x, hx⟩)) = _ • (a • ⟨x, hx⟩ : VV K sg)
    rw [map_smul, map_smul, h1, smul_comm]
end Bilinear
end GlobalTheory.BranchNorm
end
end
section
open MvPolynomial Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br
open scoped ComplexOrder Matrix
noncomputable section
namespace GlobalTheory.BranchNorm
section One
open Formalism.GradedWeylDivisibility GlobalTheory.BrCompare
variable {K : Type} [Field K] {n : ℕ}
variable {lam : DomWeight (n + 1)} {sg : DomWeight n}
theorem xi_ne (hI : Interlace rfl lam sg) (hS : SameShift lam sg) : xiBr K rfl lam sg ≠ 0 := by
  intro h0
  have h := coefOne_xi (K := K) hI hS
  rw [h0] at h
  exact Formalism.GradedWeylDivisibility.hwNe K n n le_rfl sg.natW (h.symm.trans (by simp [coefOne]))
end One
end GlobalTheory.BranchNorm
end
end
section
open MvPolynomial Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br
open scoped ComplexOrder Matrix
noncomputable section
namespace GlobalTheory.BranchNorm
section One
open Formalism.GradedWeylDivisibility GlobalTheory.BrCompare
variable {K : Type} [Field K] {n : ℕ}
variable {lam : DomWeight (n + 1)} {sg : DomWeight n}
theorem kapBr_pos (hI : Interlace rfl lam sg) (hS : SameShift lam sg) : 0 < kapBr ℝ rfl lam sg :=
  div_pos (fockB_pos (xi_ne hI hS)) (fockB_pos (Formalism.GradedWeylDivisibility.hwNe ℝ _ _ le_rfl _))
end One
end GlobalTheory.BranchNorm
end
end
section
open MvPolynomial Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br
open scoped ComplexOrder Matrix
noncomputable section
namespace GlobalTheory.BranchNorm
open GlobalTheory.IndefiniteRowSideFullHecke.ScaledCoisometryNorms GlobalTheory.BranchFormula
theorem brNorm : BrNorm := by
  intro K _ _ s hs ι _ N n hN lam sg hI hS G' hG' g t T hT ht
  subst hN
  have : CharZero K := (RingHom.charZero_iff s.injective).2 inferInstance
  have ht0 : ∀ τ, 0 < ‖s (t τ)‖ ^ 2 := fun τ => by
    refine lt_of_le_of_ne (sq_nonneg _) fun h => hT.ne' ?_
    have := ht τ
    rw [← h] at this
    exact_mod_cast (by simpa using this.symm : (T : ℂ) = 0)
  have hg : ∀ τ, s (g τ) = ((T / ‖s (t τ)‖ ^ 2 : ℝ) : ℂ) := fun τ => by
    rw [Complex.ofReal_div, ← ht τ, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (ht0 τ).ne')]
  have hg0 : ∀ τ, 0 < s (g τ) := fun τ => by rw [hg]; exact Complex.zero_lt_real.2 (div_pos hT (ht0 τ))
  have hb : ∀ τ, IsBlock rfl (sumGram (n + 1) (G' τ) (g τ)) (G' τ) (g τ) := fun τ => sumGram_entries rfl _ _
  have hG : ∀ τ, ((sumGram (n + 1) (G' τ) (g τ)).map s).PosDef := fun τ =>
    IsBlock.posDef (A := (G' τ).map s) (t := s (g τ)) ⟨fun a b => congrArg s ((hb τ).1 a b),
      fun a => ⟨(congrArg s ((hb τ).2.1 a).1).trans (map_zero s), (congrArg s ((hb τ).2.1 a).2).trans (map_zero s)⟩,
      congrArg s (hb τ).2.2⟩ (hG' τ) (hg0 τ)
  choose u' hu' using fun τ => exists_GL s (hG' τ)
  choose u hu using fun τ => exists_GL s (hG τ)
  have hA := adjoint hI hS u' u g t (fun τ h => (hg0 τ).ne' (by rw [h, map_zero])) fun τ => by rw [hu, hu']; exact hb τ
  simp only [hu, hu'] at hA
  set A := star (∏ τ, (t τ * g τ) ^ (-nBr (lam τ) (sg τ))) • tr K lam sg with hAdef
  set k : K := (∏ τ, t τ ^ (-nBr (lam τ) (sg τ))) * star (∏ τ, (t τ * g τ) ^ (-nBr (lam τ) (sg τ))) *
    ((∏ τ, ((cBr rfl (lam τ) (sg τ) : ℤ) : K)) * brConst rfl K lam sg) with hkdef
  have hPA : ∀ y, brAt rfl lam sg t (A y) = k • y := fun y => by
    rw [brAt, hAdef, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, br_tr hI hS, smul_smul, smul_smul]
  have hk : s k = (brSq rfl lam sg T : ℝ) := by
    simp only [hkdef, brSq, brConst, map_mul, map_prod, hs, star_prod, map_zpow₀, star_zpow₀, map_intCast, kapBr_map,
      Complex.ofReal_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun τ _ => ?_
    have e1 : ((kapBr ℝ rfl (lam τ) (sg τ) : ℝ) : ℂ) = kapBr ℂ rfl (lam τ) (sg τ) := kapBr_map Complex.ofRealHom
    have e2 : s (t τ) * star (s (t τ) * s (g τ)) = (T : ℂ) := by
      rw [star_mul', (IsSelfAdjoint.of_nonneg (hg0 τ).le).star_eq, ← mul_assoc, ← ht τ, Complex.star_def,
        Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [← mul_zpow, e2]
    push_cast
    rw [e1]
    ring
  have hκ : 0 < brSq rfl lam sg T := Finset.prod_pos fun τ _ => mul_pos (zpow_pos hT _)
    (mul_pos (sq_pos_of_ne_zero (Int.cast_ne_zero.2 (cBr_ne (hI τ)))) (kapBr_pos (hI τ) (hS τ)))
  have hAA : ∀ y y', s (pairK lam (fun τ => sumGram (n + 1) (G' τ) (g τ)) (A y) (A y')) =
      (brSq rfl lam sg T : ℝ) * s (pairK sg G' y y') := fun y y' => by
    rw [hA, hPA, map_smul, smul_eq_mul, map_mul, hk]
  refine ⟨hκ, ⟨A, hA, hAA⟩, fun f => norm_le s hs _ _ (pairK_star s hs lam hG) (pairK_star s hs sg hG')
    (pairK_pos s hs lam hG) _ A hA hk hκ hPA f, A (hiV K sg), fun h0 => ?_, ?_⟩
  · have h1 := hPA (hiV K sg)
    rw [h0, map_zero] at h1
    rcases smul_eq_zero.1 h1.symm with h | h
    · rw [h, map_zero] at hk
      exact hκ.ne (by exact_mod_cast hk)
    · have h2 := pairingBExtremal_holds K ι n sg 1
      have h3 : extVV K sg = 0 := congrArg Subtype.val h
      rw [extVV, ten] at h3
      rw [ten, h3] at h2
      simp at h2
  · rw [nrmSq, nrmSq, hAA, hPA, map_smul, (pairK sg G').map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
      map_mul s k, hk, map_mul s, starRingEnd_apply, hs, hk]
    simp
end GlobalTheory.BranchNorm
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
open MvPolynomial Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br
open scoped ComplexOrder Matrix
noncomputable section
open GlobalTheory GlobalTheory.BranchNorm
theorem solution : GlobalTheory.IndefiniteRowSideFullHecke.OrthogonalNormSquareSum.LastMapNorm := by
  exact GlobalTheory.BrNormCompare.lastMapNorm_iff_brNorm.2 brNorm
