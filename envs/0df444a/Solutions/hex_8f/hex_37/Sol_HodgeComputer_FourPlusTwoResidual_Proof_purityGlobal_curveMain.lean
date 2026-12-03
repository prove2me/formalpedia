-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.purityGlobal_curveMain
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:47:51.61476+00:00
-- url     : https://prove2.me/submissions/642ff43f-3f56-4dcd-9428-1ae20b578cc2

import Definitions.hex_00.hex_9a.Def_HodgeComputerFPT_PurityGlobal_CurveCech
import Theorems.hex_26.hex_6e.Thm_HodgeComputer_FourPlusTwoResidual_Proof_purityGlobal_curveDvr
import Theorems.hex_48.hex_6f.Thm_HodgeComputer_FourPlusTwoResidual_Proof_purityGlobal_curveLoc
import Theorems.hex_3b.hex_e2.Thm_HodgeComputer_FourPlusTwoResidual_Proof_purityGlobal_curveH0

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace Limits
open HodgeComputer.CechDeRham FptCech FptNormContactMap FptNormContactSeed FptGysinClass FptPurityBadLocus

namespace FptPurityGlobal

private lemma isIntegral_K_of_derL_eq_zero {x : LGamma} (hx : derL x = 0) :
    IsIntegral K x :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityGlobal_curveDvr).isIntegral_K_of_derL_eq_zero hx

private lemma kaehlerMap_injective_of_der {A L : Type} [CommRing A] [IsDedekindDomain A]
    [Algebra K A] [Algebra (Polynomial K) A] [IsScalarTower K (Polynomial K) A]
    [Module.Finite (Polynomial K) A]
    [Field L] [Algebra K L] [Algebra A L] [IsScalarTower K A L] [IsFractionRing A L]
    (der : Derivation K L L) (hker_der : ∀ x : L, der x = 0 → IsIntegral K x) :
    Function.Injective (kaehlerMap (IsScalarTower.toAlgHom K A L)) :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityGlobal_curveLoc).kaehlerMap_injective_of_der der hker_der

private lemma no_pole_of_der {A L : Type} [CommRing A] [IsDedekindDomain A]
    [Algebra K A] [Algebra (Polynomial K) A] [IsScalarTower K (Polynomial K) A]
    [Module.Finite (Polynomial K) A]
    [Field L] [Algebra K L] [Algebra A L] [IsScalarTower K A L] [IsFractionRing A L]
    (der : Derivation K L L) (hker_der : ∀ x : L, der x = 0 → IsIntegral K x)
    (ω : KaehlerDifferential K A) (x : L)
    (hωx : kaehlerMap (IsScalarTower.toAlgHom K A L) ω = KaehlerDifferential.D K L x) :
    ∃ a : A, algebraMap A L a = x :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityGlobal_curveLoc).no_pole_of_der der hker_der ω x hωx

private lemma isIntegral_K_of_derLInf_eq_zero {y : LGammaInf} (hy : derLInf y = 0) :
    IsIntegral K y :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityGlobal_curveLoc).isIntegral_K_of_derLInf_eq_zero hy

private theorem curveC_H0_restrict_bijective :
    Function.Bijective (H_dR_pullback (f := curveU1.ι) (sY := sC) rfl ⟨curveU1Cover1⟩ ⟨curveCover2⟩ 0) :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityGlobal_curveH0).curveC_H0_restrict_bijective

private lemma deRhamSecRes_eq_injective {U V : curveC.Opens} (hUV : U = V) (p : ℕ) :
    Function.Injective (deRhamSecRes sC (le_of_eq hUV) p) := by
  subst hUV
  rw [deRhamSecRes_id]
  exact Function.injective_id

private lemma curveC_1cocycle_d02
    (c : (cechDeRhamComplex sC covC2).obj 1)
    (hc_cyc : KBicomplex.totD (cechDeRhamBicomplex sC covC2) 1 c = 0)
    (α : Fin 3 → Fin 2) :
    ∑ k : Fin 3, (-1 : ℤ) ^ k.1 • deRhamSecRes sC (opensInter_le_face covC2.open_ α k) 0
      (c 0 1 ⟨rfl⟩ (α ∘ k.succAbove)) = 0 := by
  have h_fn := congrFun (congrFun (congrFun hc_cyc 0) (1 + 1)) ⟨rfl⟩
  rw [KBicomplex.totD_zero_succ (cechDeRhamBicomplex sC covC2) 1 1 ⟨rfl⟩ c] at h_fn
  exact congrFun h_fn α

private lemma curveC_1cocycle_entry_00
    (c : (cechDeRhamComplex sC covC2).obj 1)
    (hc_cyc : KBicomplex.totD (cechDeRhamBicomplex sC covC2) 1 c = 0) :
    c 0 1 ⟨rfl⟩ ![0, 0] = 0 := by
  have h := curveC_1cocycle_d02 c hc_cyc ![0, 0, 0]
  rw [Fin.sum_univ_three] at h
  have hf : ∀ k : Fin 3, (![0, 0, 0] : Fin 3 → Fin 2) ∘ k.succAbove = ![0, 0] := fun k => by
    funext i; fin_cases i <;> fin_cases k <;> rfl
  have hle : covC2.inter (![0, 0, 0] : Fin 3 → Fin 2) = covC2.inter (![0, 0] : Fin 2 → Fin 2) := by
    ext x
    change x ∈ opensInter covC2.open_ ![0, 0, 0] ↔ x ∈ opensInter covC2.open_ ![0, 0]
    rw [mem_opensInter, mem_opensInter]
    constructor
    · intro hx k; fin_cases k <;> exact hx 0
    · intro hx k; fin_cases k <;> exact hx 0
  rw [deRhamSecRes_face_congr (hf 0) (le_of_eq hle) (c 0 1 ⟨rfl⟩),
    deRhamSecRes_face_congr (hf 1) (le_of_eq hle) (c 0 1 ⟨rfl⟩),
    deRhamSecRes_face_congr (hf 2) (le_of_eq hle) (c 0 1 ⟨rfl⟩)] at h
  simp only [Fin.val_zero, pow_zero, Fin.val_one, pow_one, neg_smul, one_smul,
    Fin.val_two, neg_one_sq, add_neg_cancel, zero_add] at h
  exact deRhamSecRes_eq_injective hle 0 (h.trans (map_zero _).symm)

private lemma curveC_1cocycle_entry_11
    (c : (cechDeRhamComplex sC covC2).obj 1)
    (hc_cyc : KBicomplex.totD (cechDeRhamBicomplex sC covC2) 1 c = 0) :
    c 0 1 ⟨rfl⟩ ![1, 1] = 0 := by
  have h := curveC_1cocycle_d02 c hc_cyc ![1, 1, 1]
  rw [Fin.sum_univ_three] at h
  have hf : ∀ k : Fin 3, (![1, 1, 1] : Fin 3 → Fin 2) ∘ k.succAbove = ![1, 1] := fun k => by
    funext i; fin_cases i <;> fin_cases k <;> rfl
  have hle : covC2.inter (![1, 1, 1] : Fin 3 → Fin 2) = covC2.inter (![1, 1] : Fin 2 → Fin 2) := by
    ext x
    change x ∈ opensInter covC2.open_ ![1, 1, 1] ↔ x ∈ opensInter covC2.open_ ![1, 1]
    rw [mem_opensInter, mem_opensInter]
    constructor
    · intro hx k; fin_cases k <;> exact hx 0
    · intro hx k; fin_cases k <;> exact hx 0
  rw [deRhamSecRes_face_congr (hf 0) (le_of_eq hle) (c 0 1 ⟨rfl⟩),
    deRhamSecRes_face_congr (hf 1) (le_of_eq hle) (c 0 1 ⟨rfl⟩),
    deRhamSecRes_face_congr (hf 2) (le_of_eq hle) (c 0 1 ⟨rfl⟩)] at h
  simp only [Fin.val_zero, pow_zero, Fin.val_one, pow_one, neg_smul, one_smul,
    Fin.val_two, neg_one_sq, add_neg_cancel, zero_add] at h
  exact deRhamSecRes_eq_injective hle 0 (h.trans (map_zero _).symm)

private lemma covC2_inter_010_eq_10 :
    covC2.inter (![0, 1, 0] : Fin 3 → Fin 2) = covC2.inter (![1, 0] : Fin 2 → Fin 2) := by
  ext x
  change x ∈ opensInter covC2.open_ ![0, 1, 0] ↔ x ∈ opensInter covC2.open_ ![1, 0]
  rw [mem_opensInter, mem_opensInter]
  constructor
  · intro hx k; fin_cases k
    · exact hx 1
    · exact hx 0
  · intro hx k; fin_cases k
    · exact hx 1
    · exact hx 0
    · exact hx 1

private lemma covC2_inter_010_le_00 :
    covC2.inter (![0, 1, 0] : Fin 3 → Fin 2) ≤ covC2.inter ![0, 0] := by
  have hf1 : (![0, 1, 0] : Fin 3 → Fin 2) ∘ (1 : Fin 3).succAbove = ![0, 0] := by
    funext i; fin_cases i <;> rfl
  rw [← hf1]
  exact opensInter_le_face covC2.open_ ![0, 1, 0] 1

private lemma covC2_inter_010_le_01 :
    covC2.inter (![0, 1, 0] : Fin 3 → Fin 2) ≤ covC2.inter ![0, 1] := by
  have hf2 : (![0, 1, 0] : Fin 3 → Fin 2) ∘ (2 : Fin 3).succAbove = ![0, 1] := by
    funext i; fin_cases i <;> rfl
  rw [← hf2]
  exact opensInter_le_face covC2.open_ ![0, 1, 0] 2

private lemma alt_sum_three_mid_zero {M : Type*} [AddCommGroup M] {a b c : M}
    (hb : b = 0)
    (h : (-1 : ℤ) ^ (0 : Fin 3).1 • a + (-1 : ℤ) ^ (1 : Fin 3).1 • b +
      (-1 : ℤ) ^ (2 : Fin 3).1 • c = 0) : a = -c := by
  subst hb
  simp only [Fin.val_zero, pow_zero, Fin.val_one, pow_one, Fin.val_two, neg_one_sq,
    one_zsmul, smul_zero, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

private lemma neg_deRhamMap_deRham0Equiv {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    [Algebra K A] [Algebra K B] [Algebra K C]
    (φ : A →ₐ[K] C) (ψ : B →ₐ[K] C) (a : A) (b : B) (hab : -φ a = ψ b) :
    -(deRhamMap φ 0 (deRham0Equiv A a)) = deRhamMap ψ 0 (deRham0Equiv B b) := by
  rw [deRhamMap_deRham0Equiv, deRhamMap_deRham0Equiv, ← map_neg, hab]

private lemma curveC_1cocycle_entry_10_neg
    (c : (cechDeRhamComplex sC covC2).obj 1)
    (hc_cyc : KBicomplex.totD (cechDeRhamBicomplex sC covC2) 1 c = 0)
    (hf00_zero : c 0 1 ⟨rfl⟩ ![0, 0] = 0) :
    deRhamSecRes sC (le_of_eq covC2_inter_010_eq_10) 0 (c 0 1 ⟨rfl⟩ ![1, 0]) =
      -deRhamSecRes sC covC2_inter_010_le_01 0 (c 0 1 ⟨rfl⟩ ![0, 1]) := by
  have h := curveC_1cocycle_d02 c hc_cyc ![0, 1, 0]
  rw [Fin.sum_univ_three] at h
  have hf0 : (![0, 1, 0] : Fin 3 → Fin 2) ∘ (0 : Fin 3).succAbove = ![1, 0] := by funext i; fin_cases i <;> rfl
  have hf1 : (![0, 1, 0] : Fin 3 → Fin 2) ∘ (1 : Fin 3).succAbove = ![0, 0] := by funext i; fin_cases i <;> rfl
  have hf2 : (![0, 1, 0] : Fin 3 → Fin 2) ∘ (2 : Fin 3).succAbove = ![0, 1] := by funext i; fin_cases i <;> rfl
  rw [deRhamSecRes_face_congr hf0 (le_of_eq covC2_inter_010_eq_10) (c 0 1 ⟨rfl⟩),
    deRhamSecRes_face_congr hf1 covC2_inter_010_le_00 (c 0 1 ⟨rfl⟩),
    deRhamSecRes_face_congr hf2 covC2_inter_010_le_01 (c 0 1 ⟨rfl⟩)] at h
  have hmid : deRhamSecRes sC covC2_inter_010_le_00 0 (c 0 1 ⟨rfl⟩ ![0, 0]) = 0 := by
    rw [hf00_zero]; exact map_zero _
  exact alt_sum_three_mid_zero hmid h

private lemma curveC_entry_10_sec_eq (f01 : O0AwayT) :
    -secRes sC covC2_inter_010_le_01 (eCov01 f01) =
      secRes sC (le_of_eq covC2_inter_010_eq_10) (secRes sC (le_of_eq covC2_inter_10) (o0AwayTSecEquiv (-f01))) := by
  change -(secRes sC covC2_inter_010_le_01 (secRes sC (le_of_eq covC2_inter_01) (o0AwayTSecEquiv f01))) =
    secRes sC (le_of_eq covC2_inter_010_eq_10) (secRes sC (le_of_eq covC2_inter_10) (o0AwayTSecEquiv (-f01)))
  rw [← map_neg, ← map_neg, ← map_neg]
  exact (AlgHom.congr_fun (secRes_comp sC covC2_inter_010_le_01 (le_of_eq covC2_inter_01)) _).trans
    (AlgHom.congr_fun (secRes_comp sC (le_of_eq covC2_inter_010_eq_10) (le_of_eq covC2_inter_10)) _).symm

private lemma curveC_1cocycle_entry_10
    (c : (cechDeRhamComplex sC covC2).obj 1)
    (hc_cyc : KBicomplex.totD (cechDeRhamBicomplex sC covC2) 1 c = 0)
    (f01 : O0AwayT) (hf01_eq : c 0 1 ⟨rfl⟩ ![0, 1] = deRham0Equiv _ (eCov01 f01))
    (hf00_zero : c 0 1 ⟨rfl⟩ ![0, 0] = 0) :
    c 0 1 ⟨rfl⟩ ![1, 0] =
      deRham0Equiv _ (secRes sC (le_of_eq covC2_inter_10) (o0AwayTSecEquiv (-f01))) := by
  apply deRhamSecRes_eq_injective covC2_inter_010_eq_10 0
  rw [curveC_1cocycle_entry_10_neg c hc_cyc hf00_zero, hf01_eq]
  exact neg_deRhamMap_deRham0Equiv (secRes sC covC2_inter_010_le_01)
    (secRes sC (le_of_eq covC2_inter_010_eq_10)) (eCov01 f01)
    (secRes sC (le_of_eq covC2_inter_10) (o0AwayTSecEquiv (-f01)))
    (curveC_entry_10_sec_eq f01)

private lemma curveC_1cocycle_offdiag_entries
    (c : (cechDeRhamComplex sC covC2).obj 1)
    (hc_cyc : KBicomplex.totD (cechDeRhamBicomplex sC covC2) 1 c = 0)
    (f01 : O0AwayT) (hf01_eq : c 0 1 ⟨rfl⟩ ![0, 1] = deRham0Equiv _ (eCov01 f01)) :
    c 0 1 ⟨rfl⟩ ![0, 0] = 0 ∧
    c 0 1 ⟨rfl⟩ ![1, 1] = 0 ∧
    c 0 1 ⟨rfl⟩ ![1, 0] =
      deRham0Equiv _ (secRes sC (le_of_eq covC2_inter_10) (o0AwayTSecEquiv (-f01))) :=
  have h00 := curveC_1cocycle_entry_00 c hc_cyc
  ⟨h00, curveC_1cocycle_entry_11 c hc_cyc, curveC_1cocycle_entry_10 c hc_cyc f01 hf01_eq h00⟩

private lemma mkCurve0Cochain_d_eq_1cocycle
    (c : (cechDeRhamComplex sC covC2).obj 1)
    (g₀ : O0Ring) (gInf : OInfRing) (f01 : O0AwayT)
    (ω₀ : KaehlerDifferential K O0Ring) (ωInf : KaehlerDifferential K OInfRing)
    (hω₀_eq : c 1 0 ⟨rfl⟩ ![0] = deRham1Equiv _ (kaehlerMap eCov0.toAlgHom ω₀))
    (hωInf_eq : c 1 0 ⟨rfl⟩ ![1] = deRham1Equiv _ (kaehlerMap eCov1.toAlgHom ωInf))
    (hf01_eq : c 0 1 ⟨rfl⟩ ![0, 1] = deRham0Equiv _ (eCov01 f01))
    (hf00_zero : c 0 1 ⟨rfl⟩ ![0, 0] = 0)
    (hf11_zero : c 0 1 ⟨rfl⟩ ![1, 1] = 0)
    (hf10_eq : c 0 1 ⟨rfl⟩ ![1, 0] =
      deRham0Equiv _ (secRes sC (le_of_eq covC2_inter_10) (o0AwayTSecEquiv (-f01))))
    (hDg₀ : KaehlerDifferential.D K O0Ring g₀ = ω₀)
    (hDgInf : KaehlerDifferential.D K OInfRing gInf = ωInf)
    (hf01_eq_diff : overlapAlgEquiv.symm (algebraMap OInfRing OInfAwayT gInf) -
      algebraMap O0Ring O0AwayT g₀ = f01) :
    (cechDeRhamComplex sC covC2).d 0 (mkCurve0Cochain g₀ gInf) = c := by
  change KBicomplex.totD (cechDeRhamBicomplex sC covC2) 0 (mkCurve0Cochain g₀ gInf) = c
  funext p q hpq
  match p, q, hpq with
  | 1, 0, _ =>
    funext α
    have hα : α = ![0] ∨ α = ![1] := by
      rcases fin_two_cases (α 0) with h0 | h1
      · left; funext i; fin_cases i; exact h0
      · right; funext i; fin_cases i; exact h1
    rcases hα with rfl | rfl
    · rw [mkCurve0Cochain_totD_10_0, hDg₀, hω₀_eq]
    · rw [mkCurve0Cochain_totD_10_1, hDgInf, hωInf_eq]
  | 0, 1, _ =>
    funext α
    have hcase : α = ![0, 0] ∨ α = ![1, 1] ∨ α = ![0, 1] ∨ α = ![1, 0] := by
      rcases fin_two_cases (α 0) with h0 | h1 <;>
        rcases fin_two_cases (α 1) with k0 | k1
      · left; funext i; fin_cases i <;> assumption
      · right; right; left; funext i; fin_cases i <;> assumption
      · right; right; right; funext i; fin_cases i <;> assumption
      · right; left; funext i; fin_cases i <;> assumption
    rcases hcase with rfl | rfl | rfl | rfl
    · rw [mkCurve0Cochain_totD_01_00, hf00_zero]
    · rw [mkCurve0Cochain_totD_01_11, hf11_zero]
    · rw [mkCurve0Cochain_totD_01_01, hf01_eq_diff, hf01_eq]
    · rw [mkCurve0Cochain_totD_01_10, hf10_eq]
      congr 3; rw [← hf01_eq_diff]; ring
  | _ + 2, _, h => exact absurd h.down (by omega)
  | 1, _ + 1, h => exact absurd h.down (by omega)
  | 0, _ + 2, h => exact absurd h.down (by omega)
  | 0, 0, h => exact absurd h.down (by omega)

private lemma curveC_1cocycle_overlap_d11
    (c : (cechDeRhamComplex sC covC2).obj 1)
    (hc_cyc : KBicomplex.totD (cechDeRhamBicomplex sC covC2) 1 c = 0)
    (hle0 : covC2.inter (![0, 1] : Fin 2 → Fin 2) ≤ covC2.inter ![1])
    (hle1 : covC2.inter (![0, 1] : Fin 2 → Fin 2) ≤ covC2.inter ![0]) :
    deRhamDiff K _ 0 (c 0 1 ⟨rfl⟩ ![0, 1]) =
      deRhamSecRes sC hle0 1 (c 1 0 ⟨rfl⟩ ![1]) -
        deRhamSecRes sC hle1 1 (c 1 0 ⟨rfl⟩ ![0]) := by
  have h11_fn := congrFun (congrFun (congrFun hc_cyc (0 + 1)) (0 + 1)) ⟨rfl⟩
  rw [KBicomplex.totD_succ_succ (cechDeRhamBicomplex sC covC2) 1 0 0 ⟨rfl⟩ c] at h11_fn
  have h11 := congrFun h11_fn ![0, 1]
  change deRhamDiff K _ 0 (c 0 1 ⟨rfl⟩ ![0, 1]) +
    (-1 : ℤ) ^ 1 • ∑ k : Fin 2, (-1 : ℤ) ^ k.1 • deRhamSecRes sC
      (opensInter_le_face covC2.open_ ![0, 1] k) 1
      (c 1 0 ⟨rfl⟩ (![0, 1] ∘ k.succAbove)) = 0 at h11
  rw [Fin.sum_univ_two] at h11
  have hf0 : (![0, 1] : Fin 2 → Fin 2) ∘ (0 : Fin 2).succAbove = ![1] := by funext i; fin_cases i; rfl
  have hf1 : (![0, 1] : Fin 2 → Fin 2) ∘ (1 : Fin 2).succAbove = ![0] := by funext i; fin_cases i; rfl
  rw [deRhamSecRes_face_congr hf0 hle0 (c 1 0 ⟨rfl⟩),
    deRhamSecRes_face_congr hf1 hle1 (c 1 0 ⟨rfl⟩)] at h11
  simp only [pow_one, neg_smul, one_smul, Fin.val_zero, pow_zero,
    Fin.val_one, ← sub_eq_add_neg] at h11
  exact sub_eq_zero.mp h11

private lemma covC2_inter_01_le_1 :
    covC2.inter (![0, 1] : Fin 2 → Fin 2) ≤ covC2.inter ![1] := by
  have hf0 : (![0, 1] : Fin 2 → Fin 2) ∘ (0 : Fin 2).succAbove = ![1] := by funext i; fin_cases i; rfl
  rw [← hf0]
  exact opensInter_le_face covC2.open_ ![0, 1] 0

private lemma covC2_inter_01_le_0 :
    covC2.inter (![0, 1] : Fin 2 → Fin 2) ≤ covC2.inter ![0] := by
  have hf1 : (![0, 1] : Fin 2 → Fin 2) ∘ (1 : Fin 2).succAbove = ![0] := by funext i; fin_cases i; rfl
  rw [← hf1]
  exact opensInter_le_face covC2.open_ ![0, 1] 1

private lemma kaehlerMap_eCov01_symm_secRes_eCov0 (ω₀ : KaehlerDifferential K O0Ring) :
    kaehlerMap eCov01.symm.toAlgHom (kaehlerMap (secRes sC covC2_inter_01_le_0) (kaehlerMap eCov0.toAlgHom ω₀)) =
      kaehlerMap (IsScalarTower.toAlgHom K O0Ring O0AwayT) ω₀ := by
  have hcomp0 : (eCov01.symm.toAlgHom.comp (secRes sC covC2_inter_01_le_0)).comp eCov0.toAlgHom =
      IsScalarTower.toAlgHom K O0Ring O0AwayT := by
    ext a
    exact (congrArg eCov01.symm (secRes_eCov0_to_01 covC2_inter_01_le_0 a)).trans (eCov01.symm_apply_apply _)
  rw [← hcomp0, kaehlerMap_comp, kaehlerMap_comp]
  rfl

private lemma kaehlerMap_eCov01_symm_secRes_eCov1 (ωInf : KaehlerDifferential K OInfRing) :
    kaehlerMap eCov01.symm.toAlgHom (kaehlerMap (secRes sC covC2_inter_01_le_1) (kaehlerMap eCov1.toAlgHom ωInf)) =
      kaehlerMap (overlapAlgEquiv.symm.toAlgHom.comp (IsScalarTower.toAlgHom K OInfRing OInfAwayT)) ωInf := by
  have hcomp1 : (eCov01.symm.toAlgHom.comp (secRes sC covC2_inter_01_le_1)).comp eCov1.toAlgHom =
      overlapAlgEquiv.symm.toAlgHom.comp (IsScalarTower.toAlgHom K OInfRing OInfAwayT) := by
    ext b
    exact (congrArg eCov01.symm (secRes_eCov1_to_01 covC2_inter_01_le_1 b)).trans (eCov01.symm_apply_apply _)
  rw [← hcomp1, kaehlerMap_comp, kaehlerMap_comp]
  rfl

private lemma deRhamDiff_eq_sub_kaehler {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    [Algebra K A] [Algebra K B] [Algebra K C]
    (φ : A →ₐ[K] C) (ψ : B →ₐ[K] C) (x : C)
    (α : KaehlerDifferential K A) (β : KaehlerDifferential K B)
    (h : deRhamDiff K C 0 (deRham0Equiv C x) =
      deRhamMap φ 1 (deRham1Equiv A α) - deRhamMap ψ 1 (deRham1Equiv B β)) :
    KaehlerDifferential.D K C x = kaehlerMap φ α - kaehlerMap ψ β := by
  rw [deRhamDiff_deRham0Equiv, deRhamMap_deRham1Equiv, deRhamMap_deRham1Equiv, ← map_sub] at h
  exact (deRham1Equiv C).injective h

private lemma curveC_1cocycle_overlap_kaehler_eq
    (c : (cechDeRhamComplex sC covC2).obj 1)
    (hc_cyc : KBicomplex.totD (cechDeRhamBicomplex sC covC2) 1 c = 0)
    (ω₀ : KaehlerDifferential K O0Ring) (ωInf : KaehlerDifferential K OInfRing) (f01 : O0AwayT)
    (hω₀_eq : c 1 0 ⟨rfl⟩ ![0] = deRham1Equiv _ (kaehlerMap eCov0.toAlgHom ω₀))
    (hωInf_eq : c 1 0 ⟨rfl⟩ ![1] = deRham1Equiv _ (kaehlerMap eCov1.toAlgHom ωInf))
    (hf01_eq : c 0 1 ⟨rfl⟩ ![0, 1] = deRham0Equiv _ (eCov01 f01)) :
    KaehlerDifferential.D K _ (eCov01 f01) =
      kaehlerMap (secRes sC covC2_inter_01_le_1) (kaehlerMap eCov1.toAlgHom ωInf) -
        kaehlerMap (secRes sC covC2_inter_01_le_0) (kaehlerMap eCov0.toAlgHom ω₀) := by
  have h11' := curveC_1cocycle_overlap_d11 c hc_cyc covC2_inter_01_le_1 covC2_inter_01_le_0
  rw [hf01_eq, hωInf_eq, hω₀_eq] at h11'
  exact deRhamDiff_eq_sub_kaehler (secRes sC covC2_inter_01_le_1) (secRes sC covC2_inter_01_le_0)
    (eCov01 f01) (kaehlerMap eCov1.toAlgHom ωInf) (kaehlerMap eCov0.toAlgHom ω₀) h11'

private lemma curveC_1cocycle_overlap_D_eq
    (c : (cechDeRhamComplex sC covC2).obj 1)
    (hc_cyc : KBicomplex.totD (cechDeRhamBicomplex sC covC2) 1 c = 0)
    (ω₀ : KaehlerDifferential K O0Ring) (ωInf : KaehlerDifferential K OInfRing) (f01 : O0AwayT)
    (hω₀_eq : c 1 0 ⟨rfl⟩ ![0] = deRham1Equiv _ (kaehlerMap eCov0.toAlgHom ω₀))
    (hωInf_eq : c 1 0 ⟨rfl⟩ ![1] = deRham1Equiv _ (kaehlerMap eCov1.toAlgHom ωInf))
    (hf01_eq : c 0 1 ⟨rfl⟩ ![0, 1] = deRham0Equiv _ (eCov01 f01)) :
    KaehlerDifferential.D K O0AwayT f01 =
      kaehlerMap (overlapAlgEquiv.symm.toAlgHom.comp (IsScalarTower.toAlgHom K OInfRing OInfAwayT)) ωInf -
        kaehlerMap (IsScalarTower.toAlgHom K O0Ring O0AwayT) ω₀ := by
  have hK := curveC_1cocycle_overlap_kaehler_eq c hc_cyc ω₀ ωInf f01 hω₀_eq hωInf_eq hf01_eq
  have hback := congrArg (kaehlerMap eCov01.symm.toAlgHom) hK
  rw [kaehlerMap_D, LinearMap.map_sub] at hback
  change KaehlerDifferential.D K O0AwayT (eCov01.symm (eCov01 f01)) = _ at hback
  rw [AlgEquiv.symm_apply_apply, kaehlerMap_eCov01_symm_secRes_eCov0,
    kaehlerMap_eCov01_symm_secRes_eCov1] at hback
  exact hback

private lemma curveC_1cocycle_push_LGamma
    (ω₀ : KaehlerDifferential K O0Ring) (ωInf : KaehlerDifferential K OInfRing)
    (f01 : O0AwayT) (g : R1)
    (hω₀_R1 : kaehlerMap (IsScalarTower.toAlgHom K O0Ring R1) ω₀ = KaehlerDifferential.D K R1 g)
    (hf01_diff : KaehlerDifferential.D K O0AwayT f01 =
      kaehlerMap (overlapAlgEquiv.symm.toAlgHom.comp (IsScalarTower.toAlgHom K OInfRing OInfAwayT)) ωInf -
        kaehlerMap (IsScalarTower.toAlgHom K O0Ring O0AwayT) ω₀) :
    kaehlerMap (IsScalarTower.toAlgHom K O0Ring LGamma) ω₀ =
      KaehlerDifferential.D K LGamma (r1ToLGamma g) ∧
    kaehlerMap (IsScalarTower.toAlgHom K OInfRing LGammaInf) ωInf =
      KaehlerDifferential.D K LGammaInf (lGammaEquivInf (r1ToLGamma g + o0AwayTToLGamma f01)) := by
  let r1ToLAlg : R1 →ₐ[K] LGamma := { __ := r1ToLGamma, commutes' := r1ToLGamma_algebraMap_K }
  let o0TToLAlg : O0AwayT →ₐ[K] LGamma :=
    { __ := o0AwayTToLGamma
      commutes' := fun c => by
        change o0AwayTToLGamma (algebraMap K O0AwayT c) = algebraMap K LGamma c
        rw [IsScalarTower.algebraMap_apply K O0Ring O0AwayT, o0AwayTToLGamma_alg,
          ← IsScalarTower.algebraMap_apply K O0Ring LGamma] }
  have hω₀_L : kaehlerMap (IsScalarTower.toAlgHom K O0Ring LGamma) ω₀ =
      KaehlerDifferential.D K LGamma (r1ToLGamma g) := by
    have hcomp : r1ToLAlg.comp (IsScalarTower.toAlgHom K O0Ring R1) =
        IsScalarTower.toAlgHom K O0Ring LGamma := by
      ext a; exact r1ToLGamma_algebraMap a
    rw [← hcomp, kaehlerMap_comp, LinearMap.comp_apply, hω₀_R1, kaehlerMap_D]
    rfl
  have hωInf_L : kaehlerMap (IsScalarTower.toAlgHom K OInfRing LGammaInf) ωInf =
      KaehlerDifferential.D K LGammaInf (lGammaEquivInf (r1ToLGamma g + o0AwayTToLGamma f01)) := by
    have hcInf : (lGammaAlgEquivInf.toAlgHom.comp o0TToLAlg).comp
        (overlapAlgEquiv.symm.toAlgHom.comp (IsScalarTower.toAlgHom K OInfRing OInfAwayT)) =
        IsScalarTower.toAlgHom K OInfRing LGammaInf := by
      ext b
      change lGammaEquivInf (o0AwayTToLGamma (overlapEquiv.symm (algebraMap OInfRing OInfAwayT b))) = _
      rw [← oInfAwayTToLGammaInf_overlapHom]
      have hinv : overlapHom (overlapEquiv.symm (algebraMap OInfRing OInfAwayT b)) =
          algebraMap OInfRing OInfAwayT b := overlapEquiv.apply_symm_apply _
      rw [hinv]
      exact oInfAwayTToLGammaInf_alg b
    have hc0 : (lGammaAlgEquivInf.toAlgHom.comp o0TToLAlg).comp (IsScalarTower.toAlgHom K O0Ring O0AwayT) =
        lGammaAlgEquivInf.toAlgHom.comp (IsScalarTower.toAlgHom K O0Ring LGamma) := by
      ext a
      change lGammaEquivInf (o0AwayTToLGamma (algebraMap O0Ring O0AwayT a)) = _
      rw [o0AwayTToLGamma_alg]; rfl
    have h1 := congrArg (kaehlerMap (lGammaAlgEquivInf.toAlgHom.comp o0TToLAlg)) hf01_diff
    rw [kaehlerMap_D, map_sub] at h1
    have hInf_eq : kaehlerMap (lGammaAlgEquivInf.toAlgHom.comp o0TToLAlg)
        (kaehlerMap (overlapAlgEquiv.symm.toAlgHom.comp (IsScalarTower.toAlgHom K OInfRing OInfAwayT)) ωInf) =
        kaehlerMap (IsScalarTower.toAlgHom K OInfRing LGammaInf) ωInf := by
      rw [← LinearMap.comp_apply, ← kaehlerMap_comp, hcInf]
    have h0_eq : kaehlerMap (lGammaAlgEquivInf.toAlgHom.comp o0TToLAlg)
        (kaehlerMap (IsScalarTower.toAlgHom K O0Ring O0AwayT) ω₀) =
        KaehlerDifferential.D K LGammaInf (lGammaEquivInf (r1ToLGamma g)) := by
      rw [← LinearMap.comp_apply, ← kaehlerMap_comp, hc0, kaehlerMap_comp, LinearMap.comp_apply,
        hω₀_L, kaehlerMap_D]
      rfl
    rw [hInf_eq, h0_eq] at h1
    rw [map_add, map_add, eq_add_of_sub_eq h1.symm, add_comm]
    rfl
  exact ⟨hω₀_L, hωInf_L⟩

/-- Restriction of `H¹_{dR}` along `curveU1.ι : U₁ ↪ C` is injective. -/
theorem curveC_H1_restrict_injective :
    Function.Injective (H_dR_pullback (f := curveU1.ι) (sY := sC) rfl ⟨curveU1Cover1⟩ ⟨curveCover2⟩ 1) := by
  rw [H_dR_pullback_eq_pullbackChainMap (f := curveU1.ι) (sY := sC) rfl
    ⟨curveU1Cover1⟩ ⟨curveCover2⟩ covU1 covC2 ρU1 hρU1 1]
  let φ := pullbackChainMap (f := curveU1.ι) (sY := sC) rfl covU1 covC2 ρU1 hρU1
  change Function.Injective (⇑(H_dR_equiv (curveU1.ι ≫ sC) ⟨curveU1Cover1⟩ covU1 1).toLinearMap ∘
    ⇑(φ.mapH 1) ∘ ⇑(H_dR_equiv sC ⟨curveCover2⟩ covC2 1).symm.toLinearMap)
  refine (H_dR_equiv (curveU1.ι ≫ sC) ⟨curveU1Cover1⟩ covU1 1).injective.comp
    (Function.Injective.comp ?_ (H_dR_equiv sC ⟨curveCover2⟩ covC2 1).symm.injective)
  rw [injective_iff_map_eq_zero]
  intro z hz0
  induction z using Submodule.Quotient.induction_on with | H cz =>
  have hcz_cyc : KBicomplex.totD (cechDeRhamBicomplex sC covC2) 1 cz.1 = 0 :=
    LinearMap.mem_ker.mp cz.2
  change φ.mapH 1 ((cechDeRhamComplex sC covC2).mkH 1 cz.1 (LinearMap.mem_ker.mp cz.2)) = 0 at hz0
  rw [KChainMap.mapH_mkH, KComplex.mkH_eq_zero_iff] at hz0
  change φ.f 1 cz.1 ∈ (cechDeRhamComplex (curveU1.ι ≫ sC) covU1).boundaries (0 + 1) at hz0
  rw [KComplex.mem_boundaries_succ_iff] at hz0
  obtain ⟨y, hy⟩ := hz0
  let ω₀ : KaehlerDifferential K O0Ring :=
    kaehlerMap eCov0.symm.toAlgHom ((deRham1Equiv _).symm (cz.1 1 0 ⟨rfl⟩ ![0]))
  let ωInf : KaehlerDifferential K OInfRing :=
    kaehlerMap eCov1.symm.toAlgHom ((deRham1Equiv _).symm (cz.1 1 0 ⟨rfl⟩ ![1]))
  let f01 : O0AwayT := eCov01.symm ((deRham0Equiv _).symm (cz.1 0 1 ⟨rfl⟩ ![0, 1]))
  let g : R1 := eCovU1.symm ((deRham0Equiv _).symm (y 0 0 ⟨rfl⟩ ![0]))
  have hω₀_eq : cz.1 1 0 ⟨rfl⟩ ![0] = deRham1Equiv _ (kaehlerMap eCov0.toAlgHom ω₀) := by
    simp only [ω₀, ← LinearMap.comp_apply, ← kaehlerMap_comp, AlgEquiv.comp_symm, kaehlerMap_id,
      LinearMap.id_apply, LinearEquiv.apply_symm_apply]
  have hωInf_eq : cz.1 1 0 ⟨rfl⟩ ![1] = deRham1Equiv _ (kaehlerMap eCov1.toAlgHom ωInf) := by
    simp only [ωInf, ← LinearMap.comp_apply, ← kaehlerMap_comp, AlgEquiv.comp_symm, kaehlerMap_id,
      LinearMap.id_apply, LinearEquiv.apply_symm_apply]
  have hf01_eq : cz.1 0 1 ⟨rfl⟩ ![0, 1] = deRham0Equiv _ (eCov01 f01) := by simp [f01]
  have hg_eq : y 0 0 ⟨rfl⟩ ![0] = deRham0Equiv _ (eCovU1 g) := by simp [g]
  -- (1) From `hy` at `(1, 0)`: `kaehlerMap (O0Ring → R1) ω₀ = D g` in `Ω¹(R1)`.
  have hω₀_R1 : kaehlerMap (IsScalarTower.toAlgHom K O0Ring R1) ω₀ = KaehlerDifferential.D K R1 g := by
    have hy' : KBicomplex.totD (cechDeRhamBicomplex (curveU1.ι ≫ sC) covU1) 0 y = φ.f 1 cz.1 := hy
    have h10_fn := congrFun (congrFun (congrFun hy' (0 + 1)) 0) ⟨rfl⟩
    rw [KBicomplex.totD_succ_zero (cechDeRhamBicomplex (curveU1.ι ≫ sC) covU1) 0 0 ⟨rfl⟩ y] at h10_fn
    have h10 := congrFun h10_fn ![0]
    dsimp only [φ] at h10
    rw [pullbackChainMap_U1_at_0_deg1 cz.1] at h10
    change deRhamDiff K _ 0 (y 0 0 ⟨rfl⟩ ![0]) =
      deRhamMap (secPullback rfl covU1_inter_0_le_preimage) 1 (cz.1 1 0 ⟨rfl⟩ ![0]) at h10
    rw [hg_eq, hω₀_eq, deRhamDiff_deRham0Equiv, deRhamMap_deRham1Equiv] at h10
    have hK := (deRham1Equiv _).injective h10
    have hback := congrArg (kaehlerMap eCovU1.symm.toAlgHom) hK
    rw [kaehlerMap_D, ← LinearMap.comp_apply, ← kaehlerMap_comp,
      ← LinearMap.comp_apply, ← kaehlerMap_comp] at hback
    change KaehlerDifferential.D K R1 (eCovU1.symm (eCovU1 g)) = _ at hback
    rw [AlgEquiv.symm_apply_apply] at hback
    have hcomp : (eCovU1.symm.toAlgHom.comp (secPullback rfl covU1_inter_0_le_preimage)).comp
        eCov0.toAlgHom = IsScalarTower.toAlgHom K O0Ring R1 := by
      ext a; exact (congrArg eCovU1.symm (secPullback_eCov0 _ a)).trans (eCovU1.symm_apply_apply _)
    rw [hcomp] at hback
    exact hback.symm
  -- (2) & (3) Overlap differential and pushforward to `LGamma` / `LGammaInf`:
  have hf01_diff := curveC_1cocycle_overlap_D_eq cz.1 hcz_cyc ω₀ ωInf f01 hω₀_eq hωInf_eq hf01_eq
  obtain ⟨hω₀_L, hωInf_L⟩ := curveC_1cocycle_push_LGamma ω₀ ωInf f01 g hω₀_R1 hf01_diff
  have hinj0 := kaehlerMap_injective_of_der (A := O0Ring) (L := LGamma) derL
    (fun _ hx => isIntegral_K_of_derL_eq_zero hx)
  have hinjInf := kaehlerMap_injective_of_der (A := OInfRing) (L := LGammaInf) derLInf
    (fun _ hx => isIntegral_K_of_derLInf_eq_zero hx)
  obtain ⟨g₀, hg₀L⟩ := no_pole_of_der (A := O0Ring) (L := LGamma) derL
    (fun _ hx => isIntegral_K_of_derL_eq_zero hx) ω₀ (r1ToLGamma g) hω₀_L
  obtain ⟨gInf, hgInfL⟩ := no_pole_of_der (A := OInfRing) (L := LGammaInf) derLInf
    (fun _ hx => isIntegral_K_of_derLInf_eq_zero hx) ωInf
    (lGammaEquivInf (r1ToLGamma g + o0AwayTToLGamma f01)) hωInf_L
  have hDg₀ : KaehlerDifferential.D K O0Ring g₀ = ω₀ := by
    apply hinj0
    rw [kaehlerMap_D, hω₀_L]
    exact congrArg (KaehlerDifferential.D K LGamma) hg₀L
  have hDgInf : KaehlerDifferential.D K OInfRing gInf = ωInf := by
    apply hinjInf
    rw [kaehlerMap_D, hωInf_L]
    exact congrArg (KaehlerDifferential.D K LGammaInf) hgInfL
  have hf01_eq_diff : overlapAlgEquiv.symm (algebraMap OInfRing OInfAwayT gInf) -
      algebraMap O0Ring O0AwayT g₀ = f01 := by
    apply o0AwayTToLGamma_injective
    apply lGammaEquivInf.injective
    have hL1 : lGammaEquivInf (o0AwayTToLGamma (overlapAlgEquiv.symm (algebraMap OInfRing OInfAwayT gInf))) =
        algebraMap OInfRing LGammaInf gInf := by
      rw [← oInfAwayTToLGammaInf_overlapHom]
      have hinv : overlapHom (overlapAlgEquiv.symm (algebraMap OInfRing OInfAwayT gInf)) =
          algebraMap OInfRing OInfAwayT gInf := overlapEquiv.apply_symm_apply _
      rw [hinv, oInfAwayTToLGammaInf_alg]
    rw [map_sub, map_sub, hL1, o0AwayTToLGamma_alg, hgInfL, hg₀L, map_add]
    ring
  obtain ⟨hf00_zero, hf11_zero, hf10_eq⟩ := curveC_1cocycle_offdiag_entries cz.1 hcz_cyc f01 hf01_eq
  change (cechDeRhamComplex sC covC2).mkH 1 cz.1 (LinearMap.mem_ker.mp cz.2) = 0
  rw [KComplex.mkH_eq_zero_iff]
  exact (KComplex.mem_boundaries_succ_iff (cechDeRhamComplex sC covC2) 0 cz.1).mpr
    ⟨mkCurve0Cochain g₀ gInf, mkCurve0Cochain_d_eq_1cocycle cz.1 g₀ gInf f01 ω₀ ωInf
      hω₀_eq hωInf_eq hf01_eq hf00_zero hf11_zero hf10_eq hDg₀ hDgInf hf01_eq_diff⟩

/-- **Curve Support Purity (`a = 2`):** `H^p_{C \ U₁}(C, Ω•) = 0` for all `p < 2`. -/
theorem curveC_support_vanish_below_two :
    ∀ p : ℤ, p < 2 →
      Subsingleton (H_dR_support (j := curveU1.ι) (sX := sC) rfl ⟨curveCover2⟩ ⟨curveU1Cover1⟩ p) :=
  H_dR_support_vanish_below_two sC curveU1 ⟨curveCover2⟩ ⟨curveU1Cover1⟩
    curveC_H0_restrict_bijective curveC_H1_restrict_injective

end FptPurityGlobal

end

theorem solution : FptPurityGlobal.PurityGlobalCurveBundle where
  curveC_H0_restrict_bijective := FptPurityGlobal.curveC_H0_restrict_bijective
  curveC_H1_restrict_injective := FptPurityGlobal.curveC_H1_restrict_injective
  curveC_support_vanish_below_two := FptPurityGlobal.curveC_support_vanish_below_two
