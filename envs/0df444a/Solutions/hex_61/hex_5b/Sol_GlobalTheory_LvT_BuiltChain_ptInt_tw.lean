-- Prove2me | solution 1 for GlobalTheory.LvT.BuiltChain.ptInt_tw
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:24:25.81921+00:00
-- url     : https://prove2.me/submissions/ed22b11b-0150-4149-8c2c-47d8a17e9ac4

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_9c.hex_d0.Def_Development_AbelianVarietyTheory_Counterexamples_PlaceInjectivity_NotPtIntZeroTarget
import Definitions.hex_b5.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StatementWithTransposeOfBranching
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_4c.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_InvTrKEmbGLApply
import Theorems.hex_51.hex_5f.Thm_Formalism_BasicNotions_factSqStable
import Theorems.hex_94.hex_08.Thm_Formalism_GradedWeylDivisibility_hwMem
import Theorems.hex_b5.hex_5b.Thm_Formalism_GradedWeylDivisibility_hwNe
import Theorems.hex_6d.hex_88.Thm_Formalism_L2_Col_nablaSq_eq_delSq
import Theorems.hex_bb.hex_a1.Thm_Formalism_L2_DIV_map_extremal
import Theorems.hex_9d.hex_73.Thm_Formalism_L2_DIV_natW_antitone
import Theorems.hex_ff.hex_34.Thm_Formalism_L2_DIV_rhoK_coe
import Theorems.hex_ae.hex_75.Thm_GlobalTheory_BranchBasis_isBasisAt_block
import Theorems.hex_0f.hex_8e.Thm_GlobalTheory_BranchFormula_brAt_eq_pullback
import Theorems.hex_2a.hex_05.Thm_GlobalTheory_BranchFormula_brOne_mem
import Theorems.hex_da.hex_97.Thm_GlobalTheory_BranchFormula_brOne_sqAct
import Theorems.hex_af.hex_83.Thm_GlobalTheory_BranchFormula_brStd_mem_delStd
import Theorems.hex_93.hex_f4.Thm_GlobalTheory_BranchFormula_cBr_eq
import Theorems.hex_75.hex_11.Thm_GlobalTheory_BranchFormula_coefLast_eq_coeff
import Theorems.hex_b0.hex_67.Thm_GlobalTheory_BranchFormula_fockF_eq
import Theorems.hex_7d.hex_bb.Thm_GlobalTheory_BranchFormula_fockF_self_ne
import Theorems.hex_a7.hex_0b.Thm_GlobalTheory_BranchFormula_isBlock_embGL
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_BranchFormula_isBlock_mul_lastGL
import Theorems.hex_dc.hex_29.Thm_GlobalTheory_BranchFormula_map_mem_delSq
import Theorems.hex_cc.hex_25.Thm_GlobalTheory_BranchFormula_map_xi
import Theorems.hex_65.hex_31.Thm_GlobalTheory_BranchFormula_normFock_smul
import Theorems.hex_d8.hex_0d.Thm_GlobalTheory_BranchFormula_projVV_coe
import Theorems.hex_a7.hex_31.Thm_GlobalTheory_BranchFormula_rename_snd_unit
import Theorems.hex_25.hex_29.Thm_GlobalTheory_BranchFormula_ten_unit
import Theorems.hex_4f.hex_29.Thm_GlobalTheory_BranchFormula_xiBr_eq
import Theorems.hex_93.hex_75.Thm_GlobalTheory_Branching_equivariant_map_eq_smul
import Theorems.hex_af.hex_eb.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InterlacingEquivariance_interlace_iff
import Theorems.hex_d3.hex_cf.Thm_GlobalTheory_LvT_BuiltChain_brAt_rhoVr
import Theorems.hex_be.hex_c4.Thm_GlobalTheory_LvT_BuiltChain_br_map
import Theorems.hex_0e.hex_e4.Thm_GlobalTheory_LvT_BuiltChain_evV_rho
import Theorems.hex_1c.hex_e9.Thm_GlobalTheory_LvT_BuiltChain_mem_dualFr_tauLat
import Theorems.hex_d5.hex_f5.Thm_GlobalTheory_LvT_BuiltChain_polOf_evV
import Theorems.hex_7f.hex_b6.Thm_GlobalTheory_LvT_BuiltChain_rho_mv_mem
import Theorems.hex_5c.hex_a8.Thm_GlobalTheory_LvT_BuiltChain_weights_ok
import Theorems.hex_2a.hex_64.Thm_GlobalTheory_LvT_PtIntTest_ptInt_iff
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
noncomputable section
namespace Formalism.BasicNotions
open NumberField
end Formalism.BasicNotions
end
end
section
open NumberField IsDedekindDomain Module MvPolynomial
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
end Formalism.L2.Col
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
open MvPolynomial NumberField IsDedekindDomain
noncomputable section
namespace GlobalTheory.BranchFormula
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br GlobalTheory.IndefiniteRowSideFullHecke.InterlacingEquivariance
open Formalism.MainNotions.PrimeDegreeVariant (embGL lastGL)
theorem integrality (h6 : Formalism.MainNotions.PrimeDegreeVariant.Conclusion6) : Integrality := by
  intro K _ _ ι _ N n hN lam sg hI hS M t ht G hG
  simp only [delK, delP, transLat, Submodule.mem_comap, Submodule.mem_iInf, LinearMap.coe_restrictScalars,
    Submodule.subtype_apply] at hG ⊢
  intro w B hB
  have hb : ∀ τ, IsBlock hN ((embGL K n N hN.symm (B τ) * lastGL K N (Units.mk0 (t τ) (ht τ)) : GL (Fin N) K) :
      Matrix (Fin N) (Fin N) K) (B τ : Matrix (Fin n) (Fin n) K) (t τ) :=
    fun τ => isBlock_mul_lastGL (isBlock_embGL K hN (B τ)) (Units.mk0 (t τ) (ht τ))
  obtain ⟨s, hs, h1⟩ := hG w _ fun τ => GlobalTheory.BranchBasis.isBasisAt_block K N n hN w (M τ) (t τ) (B τ) _ (hb τ) (hB τ)
  refine ⟨s, hs, ?_⟩
  rw [← rhoK_coe] at h1 ⊢
  rw [← brAt_eq_pullback hN hI hS B _ t ht hb G]
  have h2 := brStd_mem_delStd (onePlace h6) hN hI hS (s • _) h1
  rw [LinearMap.map_smul_of_tower] at h2
  exact h2
end GlobalTheory.BranchFormula
end
end
section
noncomputable section
namespace GlobalTheory.LvT.BuiltChain
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2 Matrix
section General
variable {E K ι : Type} [Field E] [NumberField E] [Field K] [NumberField K] [Fintype ι] (emb : ι → E →+* K)
omit [Fintype ι]
theorem dualFr_tauLat_sum {N n : ℕ} (hN : N = n + 1) (τ : ι) {t : E} (ht : t ≠ 0) (L : Submodule (𝓞 E) (Fin N → E))
    (L' : Submodule (𝓞 E) (Fin n → E))
    (hL : ∀ x, x ∈ L ↔ iniH hN x ∈ L' ∧ t * x (Br.iL hN) ∈ (1 : Submodule (𝓞 E) E)) :
    dualFr (tauLat emb τ L) = Br.sumLat hN (dualFr (tauLat emb τ L')) (emb τ t) := by
  subst hN
  ext φ
  rw [mem_dualFr_tauLat]
  change _ ↔ (fun a : Fin n => φ a.castSucc) ∈ dualFr (tauLat emb τ L') ∧ ∃ c : 𝓞 K, φ (Fin.last n) = (c : K) * emb τ t
  replace hL : ∀ x, x ∈ L ↔ (fun a : Fin n => x a.castSucc) ∈ L' ∧ t * x (Fin.last n) ∈ (1 : Submodule (𝓞 E) E) := hL
  rw [mem_dualFr_tauLat]
  have e : ∀ y : Fin (n + 1) → E, φ ⬝ᵥ (fun a => emb τ (y a)) =
      (fun a : Fin n => φ a.castSucc) ⬝ᵥ (fun a => emb τ (y a.castSucc)) + φ (Fin.last n) * emb τ (y (Fin.last n)) := by
    intro y
    simp only [dotProduct, Fin.sum_univ_castSucc]
  have ht' : emb τ t ≠ 0 := (map_ne_zero _).2 ht
  constructor
  · intro h
    refine ⟨fun y hy => ?_, ?_⟩
    · have := h (Fin.snoc y 0) ((hL _).2 ⟨by simpa using hy, by simp⟩)
      rw [e] at this
      simpa using this
    · have := h (Fin.snoc (0 : Fin n → E) t⁻¹) ((hL _).2 ⟨by simp only [Fin.snoc_castSucc]; exact L'.zero_mem, by
        rw [Fin.snoc_last, mul_inv_cancel₀ ht]; exact Submodule.mem_one.2 ⟨1, map_one _⟩⟩)
      rw [e] at this
      simp only [Fin.snoc_castSucc, Fin.snoc_last, Pi.zero_apply, map_zero] at this
      have h0 : (fun a : Fin n => φ a.castSucc) ⬝ᵥ (fun _ => (0 : K)) = 0 := dotProduct_zero _
      rw [h0, zero_add, map_inv₀] at this
      obtain ⟨c, hc⟩ := Submodule.mem_one.1 this
      refine ⟨c, ?_⟩
      change _ = algebraMap (𝓞 K) K c * _
      rw [hc, inv_mul_cancel_right₀ ht']
  · rintro ⟨h1, c, hc⟩ y hy
    obtain ⟨h2, h3⟩ := (hL y).1 hy
    obtain ⟨r, hr⟩ := Submodule.mem_one.1 h3
    rw [e]
    refine Submodule.add_mem _ (h1 _ h2) ?_
    rw [hc, mul_assoc, ← map_mul, ← hr]
    exact Submodule.mem_one.2 ⟨c * RingOfIntegers.mapRingHom (emb τ) r, by rw [map_mul]; rfl⟩
end General
end GlobalTheory.LvT.BuiltChain
end
end
section
noncomputable section
namespace GlobalTheory.LvT.BuiltChain
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2 Matrix
section General
variable {E K ι : Type} [Field E] [NumberField E] [Field K] [NumberField K] [Fintype ι] (emb : ι → E →+* K)
variable [StarRing E] [StarRing K] (σ : K →+* ℂ)
variable {R : Ranks} {I : ChainIn E K ι R} (Q : PerIn I) (hc : ι → HCParam R)
theorem exists_image (h6 : Formalism.MainNotions.PrimeDegreeVariant.Conclusion6) (hI : I.Ok) (hQ : Q.Ok)
    (hW : ∀ τ, Br.Interlace (N_m_succ R) (lamT hc R.m τ) (Q.sgT τ)) (hS : ∀ τ, Br.SameShift (lamT hc R.m τ) (Q.sgT τ))
    (hF : ((I.S R.m).fam emb (lamT hc R.m)).Ok) (hP : (Q.S'.fam emb Q.sgT).Ok)
    (x : (I.S R.m).FormsK emb (lamT hc R.m) hF) (hx : x ∈ ((I.S R.m).hlat emb (lamT hc R.m) hF).L) :
    ∃ y ∈ (Q.S'.hlat emb Q.sgT hP).L, Q.S'.embF emb σ Q.sgT hP y =
      (Q.per emb σ hI hQ hc).lowerMap ((Q.per emb σ hI hQ hc).evz ((I.S R.m).embF emb σ (lamT hc R.m) hF x)) := by
  let v : Q.S'.Cl → Formalism.L2.DIV.VV K (lamT hc R.m) := fun c =>
    (I.S R.m).rho emb (lamT hc R.m) Q.b0 ((I.S R.m).mv Q.b0 (Q.tilPt c)) (x.1 (Q.tilC c))
  let B := Br.brAt (N_m_succ R) (lamT hc R.m) Q.sgT (fun τ => emb τ Q.tz)
  refine ⟨⟨fun c => B (v c), fun c g => ?_⟩, fun c => ?_, funext fun c => ?_⟩
  · have h1 : (I.S R.m).rho emb (lamT hc R.m) Q.b0 (((I.S R.m).mv Q.b0 (Q.tilPt c))⁻¹ * Q.ext c.1 g.1 *
        (I.S R.m).mv Q.b0 (Q.tilPt c)) (x.1 (Q.tilC c)) = x.1 (Q.tilC c) := x.2 (Q.tilC c) (Q.stabMap hQ c g)
    have h2 : (I.S R.m).rho emb (lamT hc R.m) Q.b0 (Q.ext c.1 g.1) (v c) = v c := by
      have h3 := congrArg ((I.S R.m).rho emb (lamT hc R.m) Q.b0 ((I.S R.m).mv Q.b0 (Q.tilPt c))) h1
      rw [← Module.End.mul_apply, ← map_mul, ← mul_assoc, mul_inv_cancel_left, map_mul, Module.End.mul_apply] at h3
      exact h3
    show ((Q.S'.chr c.1 g.1 : Kˣ) : K) • rhoVr emb Q.sgT (Q.S'.gam c.1 g.1) (B (v c)) = B (v c)
    rw [← brAt_rhoVr emb (N_m_succ R) hW hS _ (Q.S'.gam c.1 g.1) ((I.S R.m).gam Q.b0 (Q.ext c.1 g.1))
      (fun z => by rw [← map_inv, ← map_inv, ← map_inv]; exact hQ.gam_ini _ _ z)
      (fun z => by rw [← map_inv, ← map_inv]; exact hQ.gam_last _ _ z), ← map_smul, ← hQ.chr_ext]
    exact congrArg B h2
  · have h2 : v c ∈ delAtr emb (lamT hc R.m) ((I.S R.m).Lsh Q.b0 (Q.til c.1 (Q.S'.rep c))) :=
      rho_mv_mem emb (I.S R.m) (lamT hc R.m) hF x hx Q.b0 (Q.tilPt c)
    refine GlobalTheory.BranchFormula.integrality h6 K ι _ _ (N_m_succ R) _ _ hW hS _ _ (fun τ => (map_ne_zero _).2 hQ.tz_ne) _ ?_
    unfold delAtr at h2
    rwa [funext fun τ => dualFr_tauLat_sum emb (N_m_succ R) τ hQ.tz_ne _ _ (hQ.Lsh_til c.1 (Q.S'.rep c))] at h2
  · show _ = fnOf (Gr emb σ (R.N R.m - 1)) (shiftOf Q.sgT) 1 (Q.br emb σ hc
      (polOf (Gr emb σ (R.N R.m)) (shiftOf (lamT hc R.m)) (fr0 emb σ (R.N R.m))
        ((I.S R.m).tr emb σ Q.b0 ((I.S R.m).mv Q.b0 (Q.tilPt c))
          (evV emb (1 : Matrix (Fin (R.N R.m)) (Fin (R.N R.m)) E) (lamT hc R.m) σ (x.1 (Q.tilC c))))))
    rw [← evV_rho, polOf_evV, br_map]
    rfl
end General
end GlobalTheory.LvT.BuiltChain
end
end
section
noncomputable section
namespace GlobalTheory.LvT.BuiltChain
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2 Matrix
variable {D : D7} {u : D.what₂.Word}
theorem ptInt_of_isBuilt (h6 : Formalism.MainNotions.PrimeDegreeVariant.Conclusion6) {X : Ch D u} (hX : IsBuilt X) : PtInt X := by
  obtain ⟨E, _, _, _, emb, I, J, Q, Z, hI, hJ, hQ, l, lf, hT, hsg, rfl⟩ := hX
  refine (PtIntTest.ptInt_iff _).2 fun x hx => ?_
  exact exists_image emb D.what₂.embLL Q (D.hcW u) h6 hI hQ (fun τ => (weights_ok Q _ emb hsg τ).1)
    (fun τ => (weights_ok Q _ emb hsg τ).2) (lf.fam _) lf.famP x hx
end GlobalTheory.LvT.BuiltChain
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
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.BuiltChain
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2 Matrix
variable {D : D7} {u : D.what₂.Word}
theorem solution (D : D7) (Tw : TwForms D) (u : D.what₂.Word) (μ : D.what₂.Tup) (hX : IsBuilt (tw Tw u μ))
    (h6 : Formalism.MainNotions.PrimeDegreeVariant.Conclusion6) : PtInt (tw Tw u μ) := by
  exact ptInt_of_isBuilt h6 hX
