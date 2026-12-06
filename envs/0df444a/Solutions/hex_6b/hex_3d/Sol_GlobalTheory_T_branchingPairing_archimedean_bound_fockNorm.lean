-- Prove2me | solution 1 for GlobalTheory.T.branchingPairing_archimedean_bound_fockNorm
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:24:31.636071+00:00
-- url     : https://prove2.me/submissions/e277378c-4b31-44f9-9602-35c49f9849f8

import Mathlib
import Definitions.hex_b5.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BranchingPairingArchimedeanBoundFockNorm
import Definitions.hex_dd.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BrPairFApply
import Definitions.hex_07.hex_2d.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_InfClassAt
import Definitions.hex_c9.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueIsFunForm
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_53.hex_39.Def_Formalism_PieriBlockIdeals_StatementLA
import Definitions.hex_4e.hex_83.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_RamBasic
import Definitions.hex_e4.hex_db.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_FormulaAt
import Definitions.hex_e0.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BranchingPairingArchimedeanBoundFockNormStatement
import Theorems.hex_51.hex_5f.Thm_Formalism_BasicNotions_factSqStable
import Theorems.hex_b5.hex_9d.Thm_Formalism_BranchingDeterminantCap_bmLift_xi
import Theorems.hex_50.hex_32.Thm_Formalism_BranchingDeterminantCap_bm_IL_of
import Theorems.hex_94.hex_08.Thm_Formalism_GradedWeylDivisibility_hwMem
import Theorems.hex_b5.hex_5b.Thm_Formalism_GradedWeylDivisibility_hwNe
import Theorems.hex_6d.hex_88.Thm_Formalism_L2_Col_nablaSq_eq_delSq
import Theorems.hex_c5.hex_97.Thm_Formalism_L2_DIV_BrJ_branching_interlacing_pairs
import Theorems.hex_bb.hex_a1.Thm_Formalism_L2_DIV_map_extremal
import Theorems.hex_9d.hex_73.Thm_Formalism_L2_DIV_natW_antitone
import Theorems.hex_5f.hex_fe.Thm_Formalism_L2_DIV_pairBK_apply
import Theorems.hex_a2.hex_03.Thm_Formalism_L2_DIV_pairingBExtremal_holds
import Theorems.hex_02.hex_01.Thm_Formalism_L2_DIV_pairingBSymm_holds
import Theorems.hex_a7.hex_76.Thm_GlobalTheory_BrCompare_coefLast_ten
import Theorems.hex_99.hex_c6.Thm_GlobalTheory_BrCompare_detShift_succ
import Theorems.hex_bd.hex_18.Thm_GlobalTheory_BrCompare_exists_block
import Theorems.hex_bf.hex_d2.Thm_GlobalTheory_BrCompare_interlace_iff
import Theorems.hex_32.hex_c0.Thm_GlobalTheory_BrCompare_sameShift_iff
import Theorems.hex_61.hex_22.Thm_GlobalTheory_BrCompare_shifted_branching_list_character
import Theorems.hex_58.hex_67.Thm_GlobalTheory_BrPairBound_pairK_one_re_nonneg
import Theorems.hex_fb.hex_5f.Thm_GlobalTheory_BrPairF_brPairF_apply
import Theorems.hex_2a.hex_05.Thm_GlobalTheory_BranchFormula_brOne_mem
import Theorems.hex_da.hex_97.Thm_GlobalTheory_BranchFormula_brOne_sqAct
import Theorems.hex_52.hex_cc.Thm_GlobalTheory_BranchFormula_brStd_rhoK
import Theorems.hex_93.hex_f4.Thm_GlobalTheory_BranchFormula_cBr_eq
import Theorems.hex_75.hex_11.Thm_GlobalTheory_BranchFormula_coefLast_eq_coeff
import Theorems.hex_b0.hex_67.Thm_GlobalTheory_BranchFormula_fockF_eq
import Theorems.hex_7d.hex_bb.Thm_GlobalTheory_BranchFormula_fockF_self_ne
import Theorems.hex_dc.hex_29.Thm_GlobalTheory_BranchFormula_map_mem_delSq
import Theorems.hex_cc.hex_25.Thm_GlobalTheory_BranchFormula_map_xi
import Theorems.hex_65.hex_31.Thm_GlobalTheory_BranchFormula_normFock_smul
import Theorems.hex_d8.hex_0d.Thm_GlobalTheory_BranchFormula_projVV_coe
import Theorems.hex_a7.hex_31.Thm_GlobalTheory_BranchFormula_rename_snd_unit
import Theorems.hex_25.hex_29.Thm_GlobalTheory_BranchFormula_ten_unit
import Theorems.hex_4f.hex_29.Thm_GlobalTheory_BranchFormula_xiBr_eq
import Theorems.hex_65.hex_40.Thm_GlobalTheory_BranchNorm_IsBlock_posDef
import Theorems.hex_7f.hex_30.Thm_GlobalTheory_BranchNorm_adjoint
import Theorems.hex_d8.hex_01.Thm_GlobalTheory_BranchNorm_cBr_ne
import Theorems.hex_16.hex_01.Thm_GlobalTheory_BranchNorm_exists_GL
import Theorems.hex_6e.hex_19.Thm_GlobalTheory_BranchNorm_fockB_pos
import Theorems.hex_e0.hex_3b.Thm_GlobalTheory_BranchNorm_kapBr_map
import Theorems.hex_23.hex_0e.Thm_GlobalTheory_BranchNorm_norm_le
import Theorems.hex_8d.hex_93.Thm_GlobalTheory_BranchNorm_pairK_eq
import Theorems.hex_6d.hex_61.Thm_GlobalTheory_BranchNorm_pairK_pos
import Theorems.hex_c5.hex_db.Thm_GlobalTheory_BranchNorm_pairK_star
import Theorems.hex_28.hex_0f.Thm_GlobalTheory_BranchNorm_tr_hi
import Theorems.hex_bc.hex_54.Thm_GlobalTheory_BranchNorm_tr_rhoK
import Theorems.hex_77.hex_41.Thm_GlobalTheory_BranchNormBound_sumGram_one
import Theorems.hex_16.hex_b6.Thm_GlobalTheory_Branching_AddColumn_colAddGen_rename_castSucc
import Theorems.hex_93.hex_75.Thm_GlobalTheory_Branching_equivariant_map_eq_smul
import Theorems.hex_9a.hex_1a.Thm_GlobalTheory_FunIsom_pairK_funEquiv_symm_le
import Theorems.hex_af.hex_eb.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InterlacingEquivariance_interlace_iff
import Theorems.hex_4f.hex_66.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ScaledCoisometryNorms_sumGram_entries
import Theorems.hex_48.hex_e5.Thm_GlobalTheory_OrbitSpan_VV_eq_span_orbit
import Theorems.hex_b6.hex_0d.Thm_GlobalTheory_Proof_TensorMapDescent_xiBr_map
import Theorems.hex_4e.hex_0b.Thm_GlobalTheory_T_branchingPairing_map_extendScalars_embedding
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
set_option maxHeartbeats 1000000

section
open MvPolynomial Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br
open scoped ComplexOrder Matrix
noncomputable section
namespace GlobalTheory.BranchNorm
section Hermitian
open GlobalTheory.BrCompare GlobalTheory.BranchFormula GlobalTheory.IndefiniteRowSideFullHecke.ScaledCoisometryNorms
variable {K : Type} [Field K] [StarRing K] {ι : Type} [Fintype ι]
theorem cV_cV {m : ℕ} (w : ι → DomWeight m) (x : VV K w) : cV w (cV w x) = x := by
  apply Subtype.ext
  change map _ (map _ x.1) = x.1
  rw [map_map, show (starRingEnd K).comp (starRingEnd K) = RingHom.id K from RingHom.ext fun a => star_star a, map_id]
end Hermitian
end GlobalTheory.BranchNorm
end
end
section
open MvPolynomial Formalism.BasicNotions Formalism.L2.DIV
open scoped Matrix ComplexOrder
noncomputable section
namespace GlobalTheory.CoefModel
variable {ι : Type} [Fintype ι] {n : ℕ}
section Hilb
variable (lam : ι → DomWeight n) {G : ι → Matrix (Fin n) (Fin n) ℂ} (hG : ∀ τ, (G τ).PosDef)
theorem inner_toHilb (x y : VV ℂ lam) : inner ℂ (toHilb lam hG x) (toHilb lam hG y) = pairK lam G x y := rfl
end Hilb
end GlobalTheory.CoefModel
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim GlobalTheory.TestLat GlobalTheory.SumSize
open Formalism.DivisionValues (vw lw)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped ComplexOrder
namespace GlobalTheory.FockCauchySchwarz
variable {ι : Type} [Fintype ι] {m : ℕ} (w : ι → DomWeight m)
theorem pairK_cs (x y : VV ℂ w) :
    ‖pairK w (fun _ => (1 : Matrix (Fin m) (Fin m) ℂ)) x y‖ ^ 2 ≤
      (pairK w (fun _ => (1 : Matrix (Fin m) (Fin m) ℂ)) x x).re *
        (pairK w (fun _ => (1 : Matrix (Fin m) (Fin m) ℂ)) y y).re := by
  have hG : ∀ _ : ι, (1 : Matrix (Fin m) (Fin m) ℂ).PosDef := fun _ => Matrix.PosDef.one
  rw [← GlobalTheory.CoefModel.inner_toHilb w hG, ← GlobalTheory.CoefModel.inner_toHilb w hG, ← GlobalTheory.CoefModel.inner_toHilb w hG]
  have h := inner_mul_inner_self_le (𝕜 := ℂ) (GlobalTheory.CoefModel.toHilb w hG x) (GlobalTheory.CoefModel.toHilb w hG y)
  rw [norm_inner_symm (GlobalTheory.CoefModel.toHilb w hG y), ← sq] at h
  exact h
end GlobalTheory.FockCauchySchwarz
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim GlobalTheory.TestLat GlobalTheory.SumSize
open Formalism.DivisionValues (vw lw)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped ComplexOrder
namespace GlobalTheory.FockCauchySchwarz
variable {ι : Type} [Fintype ι] {m : ℕ} (w : ι → DomWeight m)
theorem pairK_one (x y : VV ℂ w) :
    pairK w (fun _ => (1 : Matrix (Fin m) (Fin m) ℂ)) x y = pairBK w (GlobalTheory.BranchNorm.cV w x) y := by
  have h := GlobalTheory.BranchNorm.pairK_eq w (1 : ι → GL (Fin m) ℂ) x y
  rw [map_one] at h
  exact h
end GlobalTheory.FockCauchySchwarz
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim GlobalTheory.TestLat GlobalTheory.SumSize
open Formalism.DivisionValues (vw lw)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped ComplexOrder
namespace GlobalTheory.FockCauchySchwarz
variable {ι : Type} [Fintype ι] {m : ℕ} (w : ι → DomWeight m)
theorem pairBK_sq_le : ∀ {ι : Type} [Fintype ι] {m : ℕ} (w : ι → DomWeight m) (x y : VV ℂ w),
    ‖pairBK w x y‖ ^ 2 ≤ (pairK w (fun _ => (1 : Matrix (Fin m) (Fin m) ℂ)) x x).re *
      (pairK w (fun _ => (1 : Matrix (Fin m) (Fin m) ℂ)) y y).re := by
  intro ι _ m w x y
  have h := pairK_cs w (GlobalTheory.BranchNorm.cV w x) y
  rw [pairK_one, pairK_one w (GlobalTheory.BranchNorm.cV w x), GlobalTheory.BranchNorm.cV_cV] at h
  rw [pairK_one w x x, pairBK_apply w (GlobalTheory.BranchNorm.cV w x), pairingBSymm_holds, ← pairBK_apply]
  exact h
end GlobalTheory.FockCauchySchwarz
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim GlobalTheory.TestLat GlobalTheory.SumSize
open Formalism.DivisionValues (vw lw)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.bilinearFockPairing_sq_le_hermitianNorms : ∀ {ι : Type} [Fintype ι] {m : ℕ} (w : ι → DomWeight m) (x y : VV ℂ w),
    ‖pairBK w x y‖ ^ 2 ≤ (pairK w (fun _ => (1 : Matrix (Fin m) (Fin m) ℂ)) x x).re *
      (pairK w (fun _ => (1 : Matrix (Fin m) (Fin m) ℂ)) y y).re := by
  first | exact @GlobalTheory.FockCauchySchwarz.pairBK_sq_le | exact GlobalTheory.FockCauchySchwarz.pairBK_sq_le | (intros; apply GlobalTheory.FockCauchySchwarz.pairBK_sq_le <;> assumption)
end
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
section
open NumberField IsDedekindDomain Module
open scoped Matrix
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
section NonVac
variable (K : Type) [Field K] {ι : Type} [Fintype ι] {n : ℕ}
end NonVac
end Formalism.L2.Col
end
end
section
open MvPolynomial NumberField IsDedekindDomain
noncomputable section
namespace GlobalTheory.BranchFormula
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br GlobalTheory.IndefiniteRowSideFullHecke.InterlacingEquivariance
open Formalism.MainNotions.PrimeDegreeVariant (embGL lastGL)
section One
variable {K : Type} [Field K] {N n : ℕ}
theorem brOne_xi [CharZero K] (hN : N = n + 1) {lam : DomWeight N} {sg : DomWeight n} (hI : Interlace hN lam sg)
    (hS : SameShift lam sg) :
    brOne K hN lam sg (xiBr K hN lam sg) = (((cBr hN lam sg : ℤ) : K) * kapBr K hN lam sg) • extremal K n sg := by
  have h := projVV_coe (fun _ : Unit => sg) ⟨_, extVV_mem K fun _ : Unit => sg⟩
  simp only [extVV, ten_unit] at h
  simp only [brOne, brStdP, LinearMap.comp_apply, AlgHom.toLinearMap_apply, Submodule.subtype_apply, LinearMap.smul_apply,
    GlobalTheory.XiTopCoef.coefLast_xi K N n hN lam sg hI hS, h, Submodule.coe_smul, map_smul, rename_snd_unit, brConst, Finset.univ_unique,
    Finset.prod_singleton]
end One
end GlobalTheory.BranchFormula
end
end
section
open MvPolynomial NumberField IsDedekindDomain
noncomputable section
namespace GlobalTheory.BranchFormula
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br GlobalTheory.IndefiniteRowSideFullHecke.InterlacingEquivariance
open Formalism.MainNotions.PrimeDegreeVariant (embGL lastGL)
theorem brOne_eq_transpose {N n : ℕ} (hN : N = n + 1) {lam : DomWeight N} {sg : DomWeight n} (hI : Interlace hN lam sg)
    (hS : SameShift lam sg) (hc : Formalism.MainNotions.PrimeDegreeVariant.cBr hN.symm lam sg ≠ 0) (hx : Formalism.MainNotions.PrimeDegreeVariant.xi ℂ hN.symm lam sg ≠ 0)
    {io : MvPolynomial (Fin n × Fin n) ℂ →ₗ[ℂ] MvPolynomial (Fin N × Fin N) ℂ}
    {br : MvPolynomial (Fin N × Fin N) ℂ →ₗ[ℂ] MvPolynomial (Fin n × Fin n) ℂ}
    (hio : Formalism.MainNotions.PrimeDegreeVariant.IsIota hN.symm lam sg io) (hbr : Formalism.MainNotions.PrimeDegreeVariant.IsBr hN.symm lam sg br)
    (hT : Formalism.MainNotions.PrimeDegreeVariant.IsTranspose lam sg io br) : ∀ f ∈ delSq ℂ N lam, brOne ℂ hN lam sg f = br f := by
  have eN := nablaSq_eq_delSq ℂ lam
  have en := nablaSq_eq_delSq ℂ sg
  obtain ⟨a, ha⟩ := GlobalTheory.Branching.equivariant_map_eq_smul n N hN.symm lam sg ((interlace_iff hN lam sg).1 hI) (brOne ℂ hN lam sg) br
    (by
      rintro ψ (rfl | rfl)
      · exact ⟨fun f _ => brOne_mem hN lam sg f, fun g f hf => brOne_sqAct hN hI hS g hf⟩
      · rw [eN, en]
        exact ⟨hbr.2.1, hbr.2.2.2.1⟩)
    (by rw [eN]; exact hbr.2.2.1)
  have hc' : ((Formalism.MainNotions.PrimeDegreeVariant.cBr hN.symm lam sg : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.2 hc
  have he : extremal ℂ n sg ∈ nablaSq ℂ n sg := Formalism.GradedWeylDivisibility.hwMem ℂ n n le_rfl _ (natW_antitone sg)
  have hxi : Formalism.MainNotions.PrimeDegreeVariant.xi ℂ hN.symm lam sg ∈ nablaSq ℂ N lam := by
    have h1 := hio.2.1 _ he
    rw [hio.2.2.2.1] at h1
    exact (Submodule.smul_mem_iff _ hc').1 h1
  obtain ⟨x1, x2⟩ := fockF_self_ne hx
  obtain ⟨e1, e2⟩ := fockF_self_ne (f := extremal ℂ N lam) (Formalism.GradedWeylDivisibility.hwNe ℂ N N le_rfl lam.natW)
  obtain ⟨s1, -⟩ := fockF_self_ne (f := extremal ℂ n sg) (Formalism.GradedWeylDivisibility.hwNe ℂ n n le_rfl sg.natW)
  have hk : kapBr ℂ hN lam sg = normFock lam (Formalism.MainNotions.PrimeDegreeVariant.xi ℂ hN.symm lam sg) (Formalism.MainNotions.PrimeDegreeVariant.xi ℂ hN.symm lam sg) := by
    rw [kapBr, normFock, fockF_eq, fockF_eq, map_xi, Formalism.L2.DIV.map_extremal, xiBr_eq]
  have hk0 : kapBr ℂ hN lam sg ≠ 0 := by rw [hk]; exact div_ne_zero x1 e1
  have hks : starRingEnd ℂ (kapBr ℂ hN lam sg) = kapBr ℂ hN lam sg := by rw [hk, normFock, map_div₀, x2, e2]
  have h1 := hT _ he _ (eN ▸ hxi)
  have h2 := brOne_xi (K := ℂ) hN hI hS
  rw [xiBr_eq, ha _ hxi, cBr_eq] at h2
  have h3 := congrArg (fun y => normFock sg ((1 : ℂ) • extremal ℂ n sg) y) h2
  have h4 := normFock_smul lam ((Formalism.MainNotions.PrimeDegreeVariant.cBr hN.symm lam sg : ℤ) : ℂ) 1 (Formalism.MainNotions.PrimeDegreeVariant.xi ℂ hN.symm lam sg)
    (Formalism.MainNotions.PrimeDegreeVariant.xi ℂ hN.symm lam sg)
  rw [one_smul, ← hio.2.2.2.1, h1, ← hk, map_one, mul_one] at h4
  have h5 : normFock sg (extremal ℂ n sg) (extremal ℂ n sg) = 1 := div_self s1
  simp only [normFock_smul, h4, h5, map_mul, hks, map_intCast, one_mul, mul_one] at h3
  have ha1 : a = 1 := by
    have := mul_right_cancel₀ (mul_ne_zero hc' hk0) (h3.trans (one_mul _).symm)
    simpa using congrArg (starRingEnd ℂ) this
  intro f hf
  rw [ha f (eN ▸ hf), ha1, one_smul]
end GlobalTheory.BranchFormula
end
end
section
open MvPolynomial NumberField IsDedekindDomain
noncomputable section
namespace GlobalTheory.BranchFormula
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br GlobalTheory.IndefiniteRowSideFullHecke.InterlacingEquivariance
open Formalism.MainNotions.PrimeDegreeVariant (embGL lastGL)
theorem onePlace (h6 : Formalism.MainNotions.PrimeDegreeVariant.Conclusion6) : OnePlace := by
  intro N n hN lam sg hI hS
  obtain ⟨hc, -, hx, -, io, br, hio, hbr, hT⟩ := h6 n N hN.symm lam sg ((interlace_iff hN lam sg).1 hI)
  have e := brOne_eq_transpose hN hI hS hc hx hio hbr hT
  have st : ∀ g, ∀ f ∈ delSq ℂ N lam, sqAct ℂ N lam g f ∈ delSq ℂ N lam := fun g => (factSqStable ℂ N lam g).2
  obtain ⟨b1, b2, ⟨f0, hf0, b3⟩, b4, b5, b6⟩ := hbr
  refine ⟨fun f hf => ?_, fun f hf => ?_, ⟨f0, hf0, ?_⟩, fun g f hf => ?_, fun a f hf => ?_, fun f hf => ?_⟩
  · rw [e _ (map_mem_delSq _ lam hf)]
    exact b1 f hf
  · rw [e f hf]; exact b2 f hf
  · rw [e f0 hf0]; exact b3
  · rw [e _ (st _ f hf), e f hf]; exact b4 g f hf
  · rw [e _ (st _ f hf), e f hf]; exact b5 a f hf
  · rw [e f hf]; exact b6 f hf
end GlobalTheory.BranchFormula
end
end
section
open MvPolynomial Formalism.BasicNotions Formalism.GradedWeylDivisibility GlobalTheory.Branching
open Formalism.MainNotions.PrimeDegreeVariant (embGL Interlace)
open scoped DirectSum
namespace GlobalTheory.Branching.AddColumn
end GlobalTheory.Branching.AddColumn
end
section
open MvPolynomial Formalism.BasicNotions Formalism.GradedWeylDivisibility GlobalTheory.Branching
open Formalism.MainNotions.PrimeDegreeVariant (embGL Interlace)
open scoped DirectSum
namespace GlobalTheory.Branching.AddColumn
end GlobalTheory.Branching.AddColumn
end
section
open MvPolynomial Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br
open scoped ComplexOrder Matrix
noncomputable section
namespace GlobalTheory.BranchNorm
section One
open Formalism.GradedWeylDivisibility GlobalTheory.BrCompare
variable {K : Type} [Field K] {n : ℕ}
open GlobalTheory.Branching.AddColumn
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
end One
end GlobalTheory.BranchNorm
end
end
section
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br
open scoped ComplexOrder
noncomputable section
namespace GlobalTheory.BranchNormBound
open GlobalTheory.BranchFormula GlobalTheory.BranchNorm GlobalTheory.IndefiniteRowSideFullHecke.ScaledCoisometryNorms
theorem const_le {n : ℕ} {lam : DomWeight (n + 1)} {sg : DomWeight n} (hI : Interlace rfl lam sg) (hS : SameShift lam sg) :
    ((cBr rfl lam sg : ℤ) : ℝ) ^ 2 * kapBr ℝ rfl lam sg ≤ Formalism.MainNotions.PrimeDegreeVariant.brBd rfl lam sg ^ 2 := by
  have hx : xiBr ℂ rfl lam sg ∈ delSq ℂ (n + 1) lam := nablaSq_eq_delSq ℂ lam ▸ xi_mem hI hS
  have h := (onePlace Formalism.L2.DIV.BrJ.branching_interlacing_pairs (n + 1) n rfl lam sg hI hS).2.2.2.2.2 _ hx
  have hk : normFock lam (xiBr ℂ rfl lam sg) (xiBr ℂ rfl lam sg) = kapBr ℂ rfl lam sg := by
    rw [kapBr, normFock, fockF_eq, fockF_eq, GlobalTheory.Proof.TensorMapDescent.xiBr_map, Formalism.L2.DIV.map_extremal]
  have e1 : ((kapBr ℝ rfl lam sg : ℝ) : ℂ) = kapBr ℂ rfl lam sg := kapBr_map Complex.ofRealHom
  obtain ⟨s1, -⟩ := fockF_self_ne (f := extremal ℂ n sg) (Formalism.GradedWeylDivisibility.hwNe ℂ n n le_rfl sg.natW)
  have h5 : normFock sg (extremal ℂ n sg) (extremal ℂ n sg) = 1 := div_self s1
  rw [brOne_xi rfl hI hS, normFock_smul, h5, hk, ← e1] at h
  simp only [map_mul, map_intCast, Complex.conj_ofReal, mul_one, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im, mul_zero, zero_mul, sub_zero, add_zero] at h
  have hp := kapBr_pos hI hS
  refine le_of_mul_le_mul_right ?_ hp
  nlinarith
end GlobalTheory.BranchNormBound
end
end
section
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br
open scoped ComplexOrder
noncomputable section
namespace GlobalTheory.BranchNormBound
open GlobalTheory.BranchFormula GlobalTheory.BranchNorm GlobalTheory.IndefiniteRowSideFullHecke.ScaledCoisometryNorms
theorem brStd_norm_le {ι : Type} [Fintype ι] {n N : ℕ} (hN : N = n + 1) (Λ : ι → DomWeight N) (σ : ι → DomWeight n)
    (hI : ∀ τ, Interlace hN (Λ τ) (σ τ)) (hS : ∀ τ, SameShift (Λ τ) (σ τ)) (x : VV ℂ Λ) :
    (pairK σ (fun _ => (1 : Matrix (Fin n) (Fin n) ℂ)) (brStd hN Λ σ x) (brStd hN Λ σ x)).re ≤
      (∏ τ, Formalism.MainNotions.PrimeDegreeVariant.brBd hN.symm (Λ τ) (σ τ) ^ 2) *
        (pairK Λ (fun _ => (1 : Matrix (Fin N) (Fin N) ℂ)) x x).re := by
  subst hN
  have h1 : ∀ m : ℕ, ((1 : Matrix (Fin m) (Fin m) ℂ).map (RingHom.id ℂ)).PosDef := fun m => by
    simpa using (Matrix.PosDef.one : (1 : Matrix (Fin m) (Fin m) ℂ).PosDef)
  have h := (brNorm ℂ (RingHom.id ℂ) (fun _ => rfl) ι (n + 1) n rfl Λ σ hI hS (fun _ => 1) (fun _ => h1 n)
    (fun _ => 1) (fun _ => 1) 1 one_pos (fun _ => by simp)).2.2.1 x
  simp only [nrmSq, sumGram_one, brAt, one_zpow, Finset.prod_const_one, one_smul, RingHom.id_apply, brSq, one_mul] at h
  have hp := pairK_pos (RingHom.id ℂ) (fun _ => rfl) Λ (G := fun _ => 1) (fun _ => h1 _) x
  refine h.trans (mul_le_mul_of_nonneg_right ?_ hp)
  exact Finset.prod_le_prod (fun τ _ => mul_nonneg (sq_nonneg _) (kapBr_pos (hI τ) (hS τ)).le)
    fun τ _ => const_le (hI τ) (hS τ)
end GlobalTheory.BranchNormBound
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim GlobalTheory.TestLat GlobalTheory.SumSize
open Formalism.DivisionValues (vw lw)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.branchingMap_hermitianNorm_le_prod_bounds : ∀ {ι : Type} [Fintype ι] {n N : ℕ} (hN : N = n + 1) (Λ : ι → DomWeight N) (σ : ι → DomWeight n),
    (∀ τ, Formalism.L2.Col.Br.Interlace hN (Λ τ) (σ τ)) → (∀ τ, Formalism.L2.Col.Br.SameShift (Λ τ) (σ τ)) → ∀ (x : VV ℂ Λ),
    (pairK σ (fun _ => (1 : Matrix (Fin n) (Fin n) ℂ)) (Formalism.L2.Col.Br.brStd hN Λ σ x) (Formalism.L2.Col.Br.brStd hN Λ σ x)).re ≤
      (∏ τ, Formalism.MainNotions.PrimeDegreeVariant.brBd hN.symm (Λ τ) (σ τ) ^ 2) * (pairK Λ (fun _ => (1 : Matrix (Fin N) (Fin N) ℂ)) x x).re := by
  first | exact @GlobalTheory.BranchNormBound.brStd_norm_le | exact GlobalTheory.BranchNormBound.brStd_norm_le | (intros; apply GlobalTheory.BranchNormBound.brStd_norm_le <;> assumption)
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim GlobalTheory.TestLat GlobalTheory.SumSize
open Formalism.DivisionValues (vw lw)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.hermitianFockNorm_adjugateSubst_symm_le : ∀ {ι : Type} [Fintype ι] {n : ℕ} (σ : ι → DomWeight n) (w : VV ℂ fun τ => (σ τ).dual),
    (pairK σ (fun _ => (1 : Matrix (Fin n) (Fin n) ℂ)) ((GlobalTheory.FunObj.funEquiv σ).symm w) ((GlobalTheory.FunObj.funEquiv σ).symm w)).re ≤
      (pairK (fun τ => (σ τ).dual) (fun _ => (1 : Matrix (Fin n) (Fin n) ℂ)) w w).re := by
  first | exact @GlobalTheory.FunIsom.pairK_funEquiv_symm_le | exact GlobalTheory.FunIsom.pairK_funEquiv_symm_le | (intros; apply GlobalTheory.FunIsom.pairK_funEquiv_symm_le <;> assumption)
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim GlobalTheory.TestLat GlobalTheory.SumSize
open Formalism.DivisionValues (vw lw)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped ComplexOrder
noncomputable section
namespace GlobalTheory.BrPairBound
theorem inf_bound : ∀ {K ι : Type} [Field K] [CharZero K] [Fintype ι] (φ : K →+* ℂ) {n N : ℕ} (hN : N = n + 1) (Λ : ι → DomWeight N)
    (σ : ι → DomWeight n), (∀ τ, Formalism.L2.Col.Br.Interlace hN (Λ τ) (σ τ)) → (∀ τ, Formalism.L2.Col.Br.SameShift (Λ τ) (σ τ)) →
    ∀ (u : VV K Λ) (v : VV K fun τ => (σ τ).dual),
    0 ≤ (pairK Λ (fun _ => (1 : Matrix (Fin N) (Fin N) ℂ)) (GlobalTheory.CoefModel.mapVV φ Λ u) (GlobalTheory.CoefModel.mapVV φ Λ u)).re ∧
    0 ≤ (pairK (fun τ => (σ τ).dual) (fun _ => (1 : Matrix (Fin n) (Fin n) ℂ)) (GlobalTheory.CoefModel.mapVV φ _ v)
      (GlobalTheory.CoefModel.mapVV φ _ v)).re ∧
    ‖φ (GlobalTheory.BrPairF.brPairF σ hN Λ u v)‖ ^ 2 ≤ (∏ τ, Formalism.MainNotions.PrimeDegreeVariant.brBd hN.symm (Λ τ) (σ τ) ^ 2) *
      (pairK Λ (fun _ => (1 : Matrix (Fin N) (Fin N) ℂ)) (GlobalTheory.CoefModel.mapVV φ Λ u) (GlobalTheory.CoefModel.mapVV φ Λ u)).re *
      (pairK (fun τ => (σ τ).dual) (fun _ => (1 : Matrix (Fin n) (Fin n) ℂ)) (GlobalTheory.CoefModel.mapVV φ _ v)
        (GlobalTheory.CoefModel.mapVV φ _ v)).re := by
  intro K ι _ _ _ φ n N hN Λ σ hI hS u v
  refine ⟨pairK_one_re_nonneg _ _, pairK_one_re_nonneg _ _, ?_⟩
  rw [GlobalTheory.T.branchingPairing_map_extendScalars_embedding φ hN Λ σ u v, GlobalTheory.BrPairF.brPairF_apply]
  set u' := GlobalTheory.CoefModel.mapVV φ Λ u
  set v' := GlobalTheory.CoefModel.mapVV φ _ v
  have h1 := GlobalTheory.T.bilinearFockPairing_sq_le_hermitianNorms σ (Formalism.L2.Col.Br.brStd hN Λ σ u') ((GlobalTheory.FunObj.funEquiv σ).symm v')
  have h2 := GlobalTheory.T.branchingMap_hermitianNorm_le_prod_bounds hN Λ σ hI hS u'
  have h3 := GlobalTheory.T.hermitianFockNorm_adjugateSubst_symm_le σ v'
  have p2 := pairK_one_re_nonneg σ ((GlobalTheory.FunObj.funEquiv σ).symm v')
  have p3 := pairK_one_re_nonneg Λ u'
  calc _ ≤ _ := h1
    _ ≤ _ := mul_le_mul h2 h3 p2 (mul_nonneg (Finset.prod_nonneg fun _ _ => sq_nonneg _) p3)
    _ = _ := by ring
end GlobalTheory.BrPairBound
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim GlobalTheory.TestLat GlobalTheory.SumSize
open Formalism.DivisionValues (vw lw)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem solution : ∀ {K ι : Type} [Field K] [CharZero K] [Fintype ι] (φ : K →+* ℂ) {n N : ℕ} (hN : N = n + 1) (Λ : ι → DomWeight N)
    (σ : ι → DomWeight n), (∀ τ, Formalism.L2.Col.Br.Interlace hN (Λ τ) (σ τ)) → (∀ τ, Formalism.L2.Col.Br.SameShift (Λ τ) (σ τ)) →
    ∀ (u : VV K Λ) (v : VV K fun τ => (σ τ).dual),
    0 ≤ (pairK Λ (fun _ => (1 : Matrix (Fin N) (Fin N) ℂ)) (GlobalTheory.CoefModel.mapVV φ Λ u) (GlobalTheory.CoefModel.mapVV φ Λ u)).re ∧
    0 ≤ (pairK (fun τ => (σ τ).dual) (fun _ => (1 : Matrix (Fin n) (Fin n) ℂ)) (GlobalTheory.CoefModel.mapVV φ _ v)
      (GlobalTheory.CoefModel.mapVV φ _ v)).re ∧
    ‖φ (GlobalTheory.BrPairF.brPairF σ hN Λ u v)‖ ^ 2 ≤ (∏ τ, Formalism.MainNotions.PrimeDegreeVariant.brBd hN.symm (Λ τ) (σ τ) ^ 2) *
      (pairK Λ (fun _ => (1 : Matrix (Fin N) (Fin N) ℂ)) (GlobalTheory.CoefModel.mapVV φ Λ u) (GlobalTheory.CoefModel.mapVV φ Λ u)).re *
      (pairK (fun τ => (σ τ).dual) (fun _ => (1 : Matrix (Fin n) (Fin n) ℂ)) (GlobalTheory.CoefModel.mapVV φ _ v)
        (GlobalTheory.CoefModel.mapVV φ _ v)).re := by
  first | exact @GlobalTheory.BrPairBound.inf_bound | exact GlobalTheory.BrPairBound.inf_bound | (intros; apply GlobalTheory.BrPairBound.inf_bound <;> assumption)
