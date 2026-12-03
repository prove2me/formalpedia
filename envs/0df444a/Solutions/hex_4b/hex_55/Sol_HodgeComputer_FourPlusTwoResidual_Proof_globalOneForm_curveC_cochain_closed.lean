-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_curveC_cochain_closed
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:59:07.763203+00:00
-- url     : https://prove2.me/submissions/558dbd43-2775-43fa-b2f9-9c08b5c990b5

import Definitions.hex_87.hex_62.Def_HodgeComputerFPT_GlobalOneForm_CurveCDeRham

set_option autoImplicit false

noncomputable section

open scoped TensorProduct Polynomial IntermediateField

namespace FptGlobalOneForm

section CurveCCochainClosedProof

open FptNormContactSeed FptNormContactMap CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

private lemma curveC_res01_right (U V : curveC.Opens)
    (hU : U = curveOpen false ⊓ curveOpen true) (hV : V = curveOpen true)
    (hle : U ≤ V) (s : OInfRing) :
    ((secEqAlgEquiv sC hU).trans secEquivCurve0Inf)
      (HodgeComputer.CechDeRham.secRes sC hle ((secEqAlgEquiv sC hV).symm (secEquivCurveInf.symm s))) =
      overlapAlgEquiv.symm (algebraMap OInfRing OInfAwayT s) := by
  subst hU; subst hV
  change secEquivCurve0Inf (HodgeComputer.CechDeRham.secRes sC hle (secEquivCurveInf.symm s)) = _
  rw [secEquivCurve0Inf_res_right, AlgEquiv.apply_symm_apply]

private lemma curveC_res01_left (U V : curveC.Opens)
    (hU : U = curveOpen false ⊓ curveOpen true) (hV : V = curveOpen false)
    (hle : U ≤ V) (s : O0Ring) :
    ((secEqAlgEquiv sC hU).trans secEquivCurve0Inf)
      (HodgeComputer.CechDeRham.secRes sC hle ((secEqAlgEquiv sC hV).symm (secEquivCurve0.symm s))) =
      algebraMap O0Ring O0AwayT s := by
  subst hU; subst hV
  change secEquivCurve0Inf (HodgeComputer.CechDeRham.secRes sC hle (secEquivCurve0.symm s)) = _
  rw [secEquivCurve0Inf_res_left, AlgEquiv.apply_symm_apply]

private lemma curveC_global_oneForm_cochain_10
    (ω₀ : KaehlerDifferential K O0Ring) (ωInf : KaehlerDifferential K OInfRing)
    (α : Fin 1 → Fin covCurveC.m) :
    curveC_global_oneForm_cochain ω₀ ωInf 1 0 ⟨rfl⟩ α =
      if h0 : (α 0).1 = 0 then
        HodgeComputer.CechDeRham.deRhamMap ((secEqAlgEquiv sC (curveC_inter_eq_0 α (Fin.ext h0))).symm.toAlgHom.comp secEquivCurve0.symm.toAlgHom) 1
          (deRham1OfKaehler ω₀)
      else
        have h1 : (α 0 : Fin 2) = (1 : Fin 2) := by
          have hlt : (α 0).1 < 2 := (α 0).isLt
          apply Fin.ext; change (α 0).1 = 1; omega
        HodgeComputer.CechDeRham.deRhamMap ((secEqAlgEquiv sC (curveC_inter_eq_1 α h1)).symm.toAlgHom.comp secEquivCurveInf.symm.toAlgHom) 1
          (deRham1OfKaehler ωInf) := rfl

private lemma curveC_hglue_O0Away
    (ω₀ : KaehlerDifferential K O0Ring) (ωInf : KaehlerDifferential K OInfRing)
    (hglue : KaehlerDifferential.map K K O0Ring LGamma ω₀ =
      HodgeComputer.CechDeRham.kaehlerMap lGammaAlgEquivInf.symm.toAlgHom (KaehlerDifferential.map K K OInfRing LGammaInf ωInf)) :
    HodgeComputer.CechDeRham.kaehlerMap (IsScalarTower.toAlgHom K O0Ring O0AwayT) ω₀ =
      HodgeComputer.CechDeRham.kaehlerMap (overlapAlgEquiv.symm.toAlgHom.comp (IsScalarTower.toAlgHom K OInfRing OInfAwayT)) ωInf := by
  apply o0AwayT_kaehler_map_injective
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← HodgeComputer.CechDeRham.kaehlerMap_comp, ← HodgeComputer.CechDeRham.kaehlerMap_comp]
  have hc0 : o0AwayTToLGammaAlg.comp (IsScalarTower.toAlgHom K O0Ring O0AwayT) =
      IsScalarTower.toAlgHom K O0Ring LGamma :=
    AlgHom.ext fun a => by
      change o0AwayTToLGamma (algebraMap O0Ring O0AwayT a) = algebraMap O0Ring LGamma a
      exact IsLocalization.Away.lift_eq tO0 _ a
  have hc1 : o0AwayTToLGammaAlg.comp (overlapAlgEquiv.symm.toAlgHom.comp
      (IsScalarTower.toAlgHom K OInfRing OInfAwayT)) =
      lGammaAlgEquivInf.symm.toAlgHom.comp (IsScalarTower.toAlgHom K OInfRing LGammaInf) :=
    AlgHom.ext fun a => o0AwayTToLGammaAlg_comp_overlap_symm a
  rw [hc0, hc1, kaehlerMap_toAlgHom_eq, HodgeComputer.CechDeRham.kaehlerMap_comp, LinearMap.comp_apply,
    kaehlerMap_toAlgHom_eq, hglue]

private lemma deRhamMap_comp_comp_one {A B C D : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    [Algebra K A] [Algebra K B] [Algebra K C] [Algebra K D]
    (f : C →ₐ[K] D) (g : B →ₐ[K] C) (h : A →ₐ[K] B) (k : A →ₐ[K] D)
    (hk : ∀ x, f (g (h x)) = k x) (ω : KaehlerDifferential K A) :
    HodgeComputer.CechDeRham.deRhamMap f 1 (HodgeComputer.CechDeRham.deRhamMap g 1
      (HodgeComputer.CechDeRham.deRhamMap h 1 (deRham1OfKaehler ω))) =
    deRham1OfKaehler (HodgeComputer.CechDeRham.kaehlerMap k ω) := by
  rw [deRhamMap_comp_apply, deRhamMap_comp_apply, show (f.comp g).comp h = k from AlgHom.ext hk,
    deRhamMap_one_deRham1OfKaehler]

private lemma curveC_eval_res01_right
    (ω₀ : KaehlerDifferential K O0Ring) (ωInf : KaehlerDifferential K OInfRing)
    (α : Fin 2 → Fin covCurveC.m) (m : Fin 2)
    (hU : covCurveC.inter α = curveOpen false ⊓ curveOpen true)
    (h1 : (α ∘ m.succAbove) 0 = (1 : Fin 2)) :
    HodgeComputer.CechDeRham.deRhamMap ((secEqAlgEquiv sC hU).trans secEquivCurve0Inf).toAlgHom 1
      (HodgeComputer.CechDeRham.deRhamSecRes sC (HodgeComputer.CechDeRham.opensInter_le_face covCurveC.open_ α m) 1
        (curveC_global_oneForm_cochain ω₀ ωInf 1 0 ⟨rfl⟩ (α ∘ m.succAbove))) =
      deRham1OfKaehler (HodgeComputer.CechDeRham.kaehlerMap
        (overlapAlgEquiv.symm.toAlgHom.comp (IsScalarTower.toAlgHom K OInfRing OInfAwayT)) ωInf) := by
  have hnot0 : ((α ∘ m.succAbove) 0).1 ≠ 0 := by rw [congrArg Fin.val h1]; decide
  rw [curveC_global_oneForm_cochain_10, dif_neg hnot0]
  exact deRhamMap_comp_comp_one _ _ _ _
    (fun s => curveC_res01_right _ _ hU (curveC_inter_eq_1 _ h1)
      (HodgeComputer.CechDeRham.opensInter_le_face covCurveC.open_ α m) s) ωInf

private lemma curveC_eval_res01_left
    (ω₀ : KaehlerDifferential K O0Ring) (ωInf : KaehlerDifferential K OInfRing)
    (α : Fin 2 → Fin covCurveC.m) (m : Fin 2)
    (hU : covCurveC.inter α = curveOpen false ⊓ curveOpen true)
    (h0 : ((α ∘ m.succAbove) 0).1 = 0) :
    HodgeComputer.CechDeRham.deRhamMap ((secEqAlgEquiv sC hU).trans secEquivCurve0Inf).toAlgHom 1
      (HodgeComputer.CechDeRham.deRhamSecRes sC (HodgeComputer.CechDeRham.opensInter_le_face covCurveC.open_ α m) 1
        (curveC_global_oneForm_cochain ω₀ ωInf 1 0 ⟨rfl⟩ (α ∘ m.succAbove))) =
      deRham1OfKaehler (HodgeComputer.CechDeRham.kaehlerMap
        (IsScalarTower.toAlgHom K O0Ring O0AwayT) ω₀) := by
  rw [curveC_global_oneForm_cochain_10, dif_pos h0]
  exact deRhamMap_comp_comp_one _ _ _ _
    (fun s => curveC_res01_left _ _ hU (curveC_inter_eq_0 _ (Fin.ext h0))
      (HodgeComputer.CechDeRham.opensInter_le_face covCurveC.open_ α m) s) ω₀

private lemma curveC_global_oneForm_cochain_closed_11_01
    (ω₀ : KaehlerDifferential K O0Ring) (ωInf : KaehlerDifferential K OInfRing)
    (hglue_O0Away : HodgeComputer.CechDeRham.kaehlerMap (IsScalarTower.toAlgHom K O0Ring O0AwayT) ω₀ =
      HodgeComputer.CechDeRham.kaehlerMap (overlapAlgEquiv.symm.toAlgHom.comp (IsScalarTower.toAlgHom K OInfRing OInfAwayT)) ωInf)
    (α : Fin 2 → Fin covCurveC.m)
    (hα0 : (α 0 : Fin 2) = (0 : Fin 2)) (hα1 : (α 1 : Fin 2) = (1 : Fin 2)) :
    HodgeComputer.CechDeRham.deRhamSecRes sC (HodgeComputer.CechDeRham.opensInter_le_face covCurveC.open_ α 0) 1
        (curveC_global_oneForm_cochain ω₀ ωInf 1 0 ⟨rfl⟩ (α ∘ (0 : Fin 2).succAbove)) =
      HodgeComputer.CechDeRham.deRhamSecRes sC (HodgeComputer.CechDeRham.opensInter_le_face covCurveC.open_ α 1) 1
        (curveC_global_oneForm_cochain ω₀ ωInf 1 0 ⟨rfl⟩ (α ∘ (1 : Fin 2).succAbove)) := by
  let eq01 : HodgeComputer.CechDeRham.Sec sC (covCurveC.inter α) ≃ₐ[K] O0AwayT :=
    (secEqAlgEquiv sC (curveC_inter_eq_01 α hα0 hα1)).trans secEquivCurve0Inf
  apply deRhamMap_injective_of_algEquiv eq01 1
  rw [curveC_eval_res01_right ω₀ ωInf α 0 (curveC_inter_eq_01 α hα0 hα1) hα1,
    curveC_eval_res01_left ω₀ ωInf α 1 (curveC_inter_eq_01 α hα0 hα1) (congrArg Fin.val hα0),
    hglue_O0Away]

private lemma curveC_global_oneForm_cochain_closed_11_10
    (ω₀ : KaehlerDifferential K O0Ring) (ωInf : KaehlerDifferential K OInfRing)
    (hglue_O0Away : HodgeComputer.CechDeRham.kaehlerMap (IsScalarTower.toAlgHom K O0Ring O0AwayT) ω₀ =
      HodgeComputer.CechDeRham.kaehlerMap (overlapAlgEquiv.symm.toAlgHom.comp (IsScalarTower.toAlgHom K OInfRing OInfAwayT)) ωInf)
    (α : Fin 2 → Fin covCurveC.m)
    (hα0 : (α 0 : Fin 2) = (1 : Fin 2)) (hα1 : (α 1 : Fin 2) = (0 : Fin 2)) :
    HodgeComputer.CechDeRham.deRhamSecRes sC (HodgeComputer.CechDeRham.opensInter_le_face covCurveC.open_ α 0) 1
        (curveC_global_oneForm_cochain ω₀ ωInf 1 0 ⟨rfl⟩ (α ∘ (0 : Fin 2).succAbove)) =
      HodgeComputer.CechDeRham.deRhamSecRes sC (HodgeComputer.CechDeRham.opensInter_le_face covCurveC.open_ α 1) 1
        (curveC_global_oneForm_cochain ω₀ ωInf 1 0 ⟨rfl⟩ (α ∘ (1 : Fin 2).succAbove)) := by
  let eq10 : HodgeComputer.CechDeRham.Sec sC (covCurveC.inter α) ≃ₐ[K] O0AwayT :=
    (secEqAlgEquiv sC (curveC_inter_eq_10 α hα0 hα1)).trans secEquivCurve0Inf
  apply deRhamMap_injective_of_algEquiv eq10 1
  rw [curveC_eval_res01_left ω₀ ωInf α 0 (curveC_inter_eq_10 α hα0 hα1) (congrArg Fin.val hα1),
    curveC_eval_res01_right ω₀ ωInf α 1 (curveC_inter_eq_10 α hα0 hα1) hα0,
    hglue_O0Away]

private lemma curveC_global_oneForm_cochain_closed_11
    (ω₀ : KaehlerDifferential K O0Ring) (ωInf : KaehlerDifferential K OInfRing)
    (hglue : KaehlerDifferential.map K K O0Ring LGamma ω₀ =
      HodgeComputer.CechDeRham.kaehlerMap lGammaAlgEquivInf.symm.toAlgHom (KaehlerDifferential.map K K OInfRing LGammaInf ωInf))
    (α : Fin 2 → Fin covCurveC.m) :
    HodgeComputer.CechDeRham.deRhamSecRes sC (HodgeComputer.CechDeRham.opensInter_le_face covCurveC.open_ α 0) 1
        (curveC_global_oneForm_cochain ω₀ ωInf 1 0 ⟨rfl⟩ (α ∘ (0 : Fin 2).succAbove)) =
      HodgeComputer.CechDeRham.deRhamSecRes sC (HodgeComputer.CechDeRham.opensInter_le_face covCurveC.open_ α 1) 1
        (curveC_global_oneForm_cochain ω₀ ωInf 1 0 ⟨rfl⟩ (α ∘ (1 : Fin 2).succAbove)) := by
  have hglue_O0Away := curveC_hglue_O0Away ω₀ ωInf hglue
  have hα0_cases : (α 0 : Fin 2) = (0 : Fin 2) ∨ (α 0 : Fin 2) = (1 : Fin 2) := by
    have hlt : (α 0).1 < 2 := (α 0).isLt
    rcases (by omega : (α 0).1 = 0 ∨ (α 0).1 = 1) with h0 | h1
    · exact Or.inl (Fin.ext h0)
    · exact Or.inr (Fin.ext h1)
  have hα1_cases : (α 1 : Fin 2) = (0 : Fin 2) ∨ (α 1 : Fin 2) = (1 : Fin 2) := by
    have hlt : (α 1).1 < 2 := (α 1).isLt
    rcases (by omega : (α 1).1 = 0 ∨ (α 1).1 = 1) with h0 | h1
    · exact Or.inl (Fin.ext h0)
    · exact Or.inr (Fin.ext h1)
  rcases hα0_cases with hα0 | hα0 <;> rcases hα1_cases with hα1 | hα1
  · have hf : α ∘ (0 : Fin 2).succAbove = α ∘ (1 : Fin 2).succAbove := by
      funext m; fin_cases m; change α 1 = α 0; rw [hα1, hα0]
    exact deRhamSecRes_face_congr sC covCurveC (fun β => curveC_global_oneForm_cochain ω₀ ωInf 1 0 ⟨rfl⟩ β) hf _ _
  · exact curveC_global_oneForm_cochain_closed_11_01 ω₀ ωInf hglue_O0Away α hα0 hα1
  · exact curveC_global_oneForm_cochain_closed_11_10 ω₀ ωInf hglue_O0Away α hα0 hα1
  · have hf : α ∘ (0 : Fin 2).succAbove = α ∘ (1 : Fin 2).succAbove := by
      funext m; fin_cases m; change α 1 = α 0; rw [hα1, hα0]
    exact deRhamSecRes_face_congr sC covCurveC (fun β => curveC_global_oneForm_cochain ω₀ ωInf 1 0 ⟨rfl⟩ β) hf _ _

private lemma totD_11_eq_zero_of_eq {M : Type*} [AddCommGroup M] (x d0 : M) (f : Fin 2 → M)
    (h1 : x = d0 + (-1 : ℤ) ^ (0 + 1) • (∑ m : Fin 2, (-1 : ℤ) ^ m.1 • f m))
    (hd0 : d0 = 0) (hf : f 0 = f 1) : x = 0 := by
  rw [h1, hd0, zero_add, Fin.sum_univ_two]
  simp only [zero_add, pow_one, neg_one_zsmul, Fin.val_zero, pow_zero, one_zsmul, Fin.val_one,
    ← sub_eq_add_neg, hf, sub_self, neg_zero]

private lemma curveC_global_oneForm_cochain_closed_02
    (ω₀ : KaehlerDifferential K O0Ring) (ωInf : KaehlerDifferential K OInfRing)
    (α : Fin 3 → Fin covCurveC.m) :
    (HodgeComputer.CechDeRham.cechDeRhamBicomplex sC covCurveC).totD 1 (curveC_global_oneForm_cochain ω₀ ωInf) 0 2 ⟨rfl⟩ α = 0 := by
  have ht : (HodgeComputer.CechDeRham.cechDeRhamBicomplex sC covCurveC).totD 1 (curveC_global_oneForm_cochain ω₀ ωInf) 0 2 ⟨rfl⟩ α =
      ∑ m : Fin 3, (-1 : ℤ) ^ m.1 •
        HodgeComputer.CechDeRham.deRhamSecRes sC (HodgeComputer.CechDeRham.opensInter_le_face covCurveC.open_ α m) 0 0 :=
    congrFun (HodgeComputer.CechDeRham.KBicomplex.totD_zero_succ
      (B := HodgeComputer.CechDeRham.cechDeRhamBicomplex sC covCurveC) (n := 1) (q := 1)
      ⟨rfl⟩ (curveC_global_oneForm_cochain ω₀ ωInf)) α
  rw [ht]
  exact Finset.sum_eq_zero fun _ _ => by rw [map_zero, zsmul_zero]

private lemma curveC_global_oneForm_cochain_closed_11_totD
    (ω₀ : KaehlerDifferential K O0Ring) (ωInf : KaehlerDifferential K OInfRing)
    (hglue : KaehlerDifferential.map K K O0Ring LGamma ω₀ =
      HodgeComputer.CechDeRham.kaehlerMap lGammaAlgEquivInf.symm.toAlgHom (KaehlerDifferential.map K K OInfRing LGammaInf ωInf))
    (α : Fin 2 → Fin covCurveC.m) :
    (HodgeComputer.CechDeRham.cechDeRhamBicomplex sC covCurveC).totD 1 (curveC_global_oneForm_cochain ω₀ ωInf) 1 1 ⟨rfl⟩ α = 0 :=
  totD_11_eq_zero_of_eq _ _ _
    (congrFun (HodgeComputer.CechDeRham.KBicomplex.totD_succ_succ
      (B := HodgeComputer.CechDeRham.cechDeRhamBicomplex sC covCurveC) (n := 1) (p := 0) (q := 0)
      ⟨rfl⟩ (curveC_global_oneForm_cochain ω₀ ωInf)) α)
    (by change HodgeComputer.CechDeRham.deRhamDiff K _ 0 0 = 0; exact map_zero _)
    (curveC_global_oneForm_cochain_closed_11 ω₀ ωInf hglue α)

private lemma curveC_global_oneForm_cochain_closed_20
    (ω₀ : KaehlerDifferential K O0Ring) (ωInf : KaehlerDifferential K OInfRing)
    (α : Fin 1 → Fin covCurveC.m) :
    (HodgeComputer.CechDeRham.cechDeRhamBicomplex sC covCurveC).totD 1 (curveC_global_oneForm_cochain ω₀ ωInf) 2 0 ⟨rfl⟩ α = 0 := by
  have hα0_cases : (α 0 : Fin 2) = (0 : Fin 2) ∨ (α 0 : Fin 2) = (1 : Fin 2) := by
    have hlt : (α 0).1 < 2 := (α 0).isLt
    rcases (by omega : (α 0).1 = 0 ∨ (α 0).1 = 1) with h0 | h1
    · exact Or.inl (Fin.ext h0)
    · exact Or.inr (Fin.ext h1)
  rcases hα0_cases with hα0 | hα0
  · let eq0 : HodgeComputer.CechDeRham.Sec sC (covCurveC.inter α) ≃ₐ[K] O0Ring :=
      (secEqAlgEquiv sC (curveC_inter_eq_0 α hα0)).trans secEquivCurve0
    exact deRhamMap_injective_of_algEquiv eq0 2 (by rw [map_zero]; exact o0_deRhamModule_two_eq_zero _)
  · let eq1 : HodgeComputer.CechDeRham.Sec sC (covCurveC.inter α) ≃ₐ[K] OInfRing :=
      (secEqAlgEquiv sC (curveC_inter_eq_1 α hα0)).trans secEquivCurveInf
    exact deRhamMap_injective_of_algEquiv eq1 2 (by rw [map_zero]; exact oInf_deRhamModule_two_eq_zero _)

theorem curveC_global_oneForm_cochain_closed
    (ω₀ : KaehlerDifferential K O0Ring) (ωInf : KaehlerDifferential K OInfRing)
    (hglue : KaehlerDifferential.map K K O0Ring LGamma ω₀ =
      HodgeComputer.CechDeRham.kaehlerMap lGammaAlgEquivInf.symm.toAlgHom (KaehlerDifferential.map K K OInfRing LGammaInf ωInf)) :
    (HodgeComputer.CechDeRham.cechDeRhamBicomplex sC covCurveC).totD 1 (curveC_global_oneForm_cochain ω₀ ωInf) = 0 := by
  funext p q h α
  rcases h with ⟨hsum⟩
  have hp2 : p ≤ 2 := by omega
  interval_cases p
  · have hq2 : q = 2 := by omega
    subst hq2
    exact curveC_global_oneForm_cochain_closed_02 ω₀ ωInf α
  · have hq1 : q = 1 := by omega
    subst hq1
    exact curveC_global_oneForm_cochain_closed_11_totD ω₀ ωInf hglue α
  · have hq0 : q = 0 := by omega
    subst hq0
    exact curveC_global_oneForm_cochain_closed_20 ω₀ ωInf α

end CurveCCochainClosedProof

end FptGlobalOneForm

end

theorem solution : FptGlobalOneForm.CurveCDeRhamBundle where
  curveC_global_oneForm_cochain_closed := FptGlobalOneForm.curveC_global_oneForm_cochain_closed
