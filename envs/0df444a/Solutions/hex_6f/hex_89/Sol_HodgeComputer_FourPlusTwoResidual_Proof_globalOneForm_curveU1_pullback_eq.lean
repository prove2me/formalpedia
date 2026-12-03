-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_curveU1_pullback_eq
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T19:02:34.799161+00:00
-- url     : https://prove2.me/submissions/f597d023-4140-4bf3-8dee-9ceacbaa43b4

import Definitions.hex_e9.hex_1d.Def_HodgeComputerFPT_GlobalOneForm_CurveCClass

set_option autoImplicit false

noncomputable section

open scoped TensorProduct Polynomial IntermediateField

namespace FptGlobalOneForm

section CurveU1PbEqProof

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
  have h1 : (α ∘ (0 : Fin 2).succAbove) 0 = (1 : Fin 2) := hα1
  have h0 : ((α ∘ (1 : Fin 2).succAbove) 0).1 = 0 := congrArg Fin.val hα0
  have hnot0 : ((α ∘ (0 : Fin 2).succAbove) 0).1 ≠ 0 := by
    change (α 1).1 ≠ 0; rw [congrArg Fin.val hα1]; decide
  change HodgeComputer.CechDeRham.deRhamMap eq01.toAlgHom 1
      (HodgeComputer.CechDeRham.deRhamMap (HodgeComputer.CechDeRham.secRes sC (HodgeComputer.CechDeRham.opensInter_le_face covCurveC.open_ α 0)) 1 _) =
    HodgeComputer.CechDeRham.deRhamMap eq01.toAlgHom 1
      (HodgeComputer.CechDeRham.deRhamMap (HodgeComputer.CechDeRham.secRes sC (HodgeComputer.CechDeRham.opensInter_le_face covCurveC.open_ α 1)) 1 _)
  rw [curveC_global_oneForm_cochain_10, curveC_global_oneForm_cochain_10,
    dif_neg hnot0, dif_pos h0,
    deRhamMap_comp_apply, deRhamMap_comp_apply,
    deRhamMap_comp_apply, deRhamMap_comp_apply, deRhamMap_one_deRham1OfKaehler,
    deRhamMap_one_deRham1OfKaehler]
  have hR : (eq01.toAlgHom.comp (HodgeComputer.CechDeRham.secRes sC (HodgeComputer.CechDeRham.opensInter_le_face covCurveC.open_ α 0))).comp
      ((secEqAlgEquiv sC (curveC_inter_eq_1 _ h1)).symm.toAlgHom.comp secEquivCurveInf.symm.toAlgHom) =
      overlapAlgEquiv.symm.toAlgHom.comp (IsScalarTower.toAlgHom K OInfRing OInfAwayT) :=
    AlgHom.ext fun s => curveC_res01_right _ _ (curveC_inter_eq_01 α hα0 hα1) (curveC_inter_eq_1 _ h1)
      (HodgeComputer.CechDeRham.opensInter_le_face covCurveC.open_ α 0) s
  have hL : (eq01.toAlgHom.comp (HodgeComputer.CechDeRham.secRes sC (HodgeComputer.CechDeRham.opensInter_le_face covCurveC.open_ α 1))).comp
      ((secEqAlgEquiv sC (curveC_inter_eq_0 _ (Fin.ext h0))).symm.toAlgHom.comp secEquivCurve0.symm.toAlgHom) =
      IsScalarTower.toAlgHom K O0Ring O0AwayT :=
    AlgHom.ext fun s => curveC_res01_left _ _ (curveC_inter_eq_01 α hα0 hα1) (curveC_inter_eq_0 _ (Fin.ext h0))
      (HodgeComputer.CechDeRham.opensInter_le_face covCurveC.open_ α 1) s
  rw [hR, hL, hglue_O0Away]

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
  have h0 : ((α ∘ (0 : Fin 2).succAbove) 0).1 = 0 := congrArg Fin.val hα1
  have h1 : (α ∘ (1 : Fin 2).succAbove) 0 = (1 : Fin 2) := hα0
  have hnot0 : ((α ∘ (1 : Fin 2).succAbove) 0).1 ≠ 0 := by
    change (α 0).1 ≠ 0; rw [congrArg Fin.val hα0]; decide
  change HodgeComputer.CechDeRham.deRhamMap eq10.toAlgHom 1
      (HodgeComputer.CechDeRham.deRhamMap (HodgeComputer.CechDeRham.secRes sC (HodgeComputer.CechDeRham.opensInter_le_face covCurveC.open_ α 0)) 1 _) =
    HodgeComputer.CechDeRham.deRhamMap eq10.toAlgHom 1
      (HodgeComputer.CechDeRham.deRhamMap (HodgeComputer.CechDeRham.secRes sC (HodgeComputer.CechDeRham.opensInter_le_face covCurveC.open_ α 1)) 1 _)
  rw [curveC_global_oneForm_cochain_10, curveC_global_oneForm_cochain_10,
    dif_pos h0, dif_neg hnot0,
    deRhamMap_comp_apply, deRhamMap_comp_apply,
    deRhamMap_comp_apply, deRhamMap_comp_apply, deRhamMap_one_deRham1OfKaehler,
    deRhamMap_one_deRham1OfKaehler]
  have hL : (eq10.toAlgHom.comp (HodgeComputer.CechDeRham.secRes sC (HodgeComputer.CechDeRham.opensInter_le_face covCurveC.open_ α 0))).comp
      ((secEqAlgEquiv sC (curveC_inter_eq_0 _ (Fin.ext h0))).symm.toAlgHom.comp secEquivCurve0.symm.toAlgHom) =
      IsScalarTower.toAlgHom K O0Ring O0AwayT :=
    AlgHom.ext fun s => curveC_res01_left _ _ (curveC_inter_eq_10 α hα0 hα1) (curveC_inter_eq_0 _ (Fin.ext h0))
      (HodgeComputer.CechDeRham.opensInter_le_face covCurveC.open_ α 0) s
  have hR : (eq10.toAlgHom.comp (HodgeComputer.CechDeRham.secRes sC (HodgeComputer.CechDeRham.opensInter_le_face covCurveC.open_ α 1))).comp
      ((secEqAlgEquiv sC (curveC_inter_eq_1 _ h1)).symm.toAlgHom.comp secEquivCurveInf.symm.toAlgHom) =
      overlapAlgEquiv.symm.toAlgHom.comp (IsScalarTower.toAlgHom K OInfRing OInfAwayT) :=
    AlgHom.ext fun s => curveC_res01_right _ _ (curveC_inter_eq_10 α hα0 hα1) (curveC_inter_eq_1 _ h1)
      (HodgeComputer.CechDeRham.opensInter_le_face covCurveC.open_ α 1) s
  rw [hL, hR, hglue_O0Away]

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

theorem curveU1_pullback_global_oneForm_eq
    (hC : Nonempty (HodgeComputer.CechDeRham.FinAffineCover curveC))
    (hU1 : Nonempty (HodgeComputer.CechDeRham.FinAffineCover curveU1.toScheme))
    (ω₀ : KaehlerDifferential K O0Ring) (ωInf : KaehlerDifferential K OInfRing)
    (hglue : KaehlerDifferential.map K K O0Ring LGamma ω₀ =
      HodgeComputer.CechDeRham.kaehlerMap lGammaAlgEquivInf.symm.toAlgHom (KaehlerDifferential.map K K OInfRing LGammaInf ωInf)) :
    let hI : covCurveU1.inter (![(0 : Fin 1)] : Fin 1 → Fin 1) = ⊤ := by
      apply Opens.ext; ext z
      change z ∈ HodgeComputer.CechDeRham.opensInter covCurveU1.open_ (![(0 : Fin 1)] : Fin 1 → Fin 1) ↔
        z ∈ (⊤ : curveU1.toScheme.Opens)
      simp [HodgeComputer.CechDeRham.mem_opensInter, covCurveU1]
    let eU1 : HodgeComputer.CechDeRham.Sec (curveU1.ι ≫ sC) (covCurveU1.inter (![(0 : Fin 1)] : Fin 1 → Fin 1)) ≃ₐ[K] R1 :=
      (hI ▸ AlgEquiv.refl : HodgeComputer.CechDeRham.Sec (curveU1.ι ≫ sC) (covCurveU1.inter (![(0 : Fin 1)] : Fin 1 → Fin 1)) ≃ₐ[K]
        HodgeComputer.CechDeRham.Sec (curveU1.ι ≫ sC) ⊤).trans secEquivCurveU1Top
    haveI : curveU1.toScheme.IsSeparated :=
      ⟨by rw [← Limits.terminal.comp_from curveU1.ι]; infer_instance⟩
    let cU1 : (HodgeComputer.CechDeRham.cechDeRhamBicomplex (curveU1.ι ≫ sC) covCurveU1).totObj 1 := fun p q _ =>
      match p, q with
      | 1, 0 => fun (α : Fin 1 → Fin 1) =>
          have hα : α = ![(0 : Fin 1)] := by funext m; fin_cases m; exact Subsingleton.elim _ _
          hα ▸ HodgeComputer.CechDeRham.deRhamMap eU1.symm.toAlgHom 1
            (deRham1OfKaehler (KaehlerDifferential.map K K O0Ring R1 ω₀))
      | _, _ => 0
    ∃ hcU1 : (HodgeComputer.CechDeRham.cechDeRhamBicomplex (curveU1.ι ≫ sC) covCurveU1).totD 1 cU1 = 0,
      HodgeComputer.CechDeRham.H_dR_pullback (f := curveU1.ι) (sX := curveU1.ι ≫ sC) (sY := sC) rfl hU1 hC 1
        (curveC_global_oneForm_class hC ω₀ ωInf hglue) =
      HodgeComputer.CechDeRham.H_dR_equiv (curveU1.ι ≫ sC) hU1 covCurveU1 1
        ((HodgeComputer.CechDeRham.cechDeRhamComplex (curveU1.ι ≫ sC) covCurveU1).mkH 1 cU1 hcU1) := by
  intro hI eU1 cU1
  have _ : curveU1.toScheme.IsSeparated :=
    ⟨by rw [← Limits.terminal.comp_from curveU1.ι]; infer_instance⟩
  let ρ : Fin covCurveU1.m → Fin covCurveC.m := fun _ => ⟨0, by decide⟩
  have hρ : ∀ i : Fin covCurveU1.m, covCurveU1.open_ i ≤ curveU1.ι ⁻¹ᵁ covCurveC.open_ (ρ i) := by
    intro i x _
    dsimp only [covCurveC, ρ]
    exact curveU1_le_curveOpen_false x.2
  have hcochain : (HodgeComputer.CechDeRham.pullbackChainMap (f := curveU1.ι) rfl covCurveU1 covCurveC ρ hρ).f 1
      (curveC_global_oneForm_cochain ω₀ ωInf) = cU1 := by
    funext p q h α
    have hsum : p + q = 1 := h.down
    have hp1 : p ≤ 1 := by omega
    interval_cases p
    · have hq1 : q = 1 := by omega
      subst hq1
      change HodgeComputer.CechDeRham.deRhamMap _ 0 0 = 0
      exact map_zero _
    · have hq0 : q = 0 := by omega
      subst hq0
      have hα : α = (![(0 : Fin 1)] : Fin 1 → Fin covCurveU1.m) := by
        funext m; fin_cases m
        apply Fin.ext
        have hlt : (α 0).1 < 1 := (α 0).isLt
        change (α 0).1 = 0
        omega
      subst hα
      apply deRhamMap_injective_of_algEquiv eU1 1
      change HodgeComputer.CechDeRham.deRhamMap eU1.toAlgHom 1 (HodgeComputer.CechDeRham.deRhamMap (HodgeComputer.CechDeRham.secPullback (f := curveU1.ι) rfl _) 1
        (curveC_global_oneForm_cochain ω₀ ωInf 1 0 ⟨rfl⟩ (ρ ∘ (![(0 : Fin 1)] : Fin 1 → Fin covCurveU1.m)))) =
        HodgeComputer.CechDeRham.deRhamMap eU1.toAlgHom 1 (HodgeComputer.CechDeRham.deRhamMap eU1.symm.toAlgHom 1
          (deRham1OfKaehler (KaehlerDifferential.map K K O0Ring R1 ω₀)))
      have h0 : ((ρ ∘ (![(0 : Fin 1)] : Fin 1 → Fin covCurveU1.m)) 0).1 = 0 := rfl
      have hle_pb : covCurveU1.inter (![(0 : Fin 1)] : Fin 1 → Fin covCurveU1.m) ≤
          curveU1.ι ⁻¹ᵁ covCurveC.inter (ρ ∘ (![(0 : Fin 1)] : Fin 1 → Fin covCurveU1.m)) := by
        change covCurveU1.inter (![(0 : Fin 1)] : Fin 1 → Fin 1) ≤ _
        rw [hI, curveC_inter_eq_0 _ (Fin.ext h0)]; exact hρ ⟨0, by decide⟩
      rw [curveC_global_oneForm_cochain_10, dif_pos h0, deRhamMap_comp_apply, deRhamMap_comp_apply,
        deRhamMap_comp_apply]
      have hR : eU1.toAlgHom.comp eU1.symm.toAlgHom = AlgHom.id K R1 :=
        AlgHom.ext fun r => eU1.apply_symm_apply r
      have hL : (eU1.toAlgHom.comp (HodgeComputer.CechDeRham.secPullback (f := curveU1.ι) rfl hle_pb)).comp
          ((secEqAlgEquiv sC (curveC_inter_eq_0 (ρ ∘ (![(0 : Fin 1)] : Fin 1 → Fin covCurveU1.m)) (Fin.ext h0))).symm.toAlgHom.comp secEquivCurve0.symm.toAlgHom) =
          IsScalarTower.toAlgHom K O0Ring R1 := by
        apply AlgHom.ext; intro s
        have hgen : ∀ (U : curveC.Opens) (hU : U = curveOpen false)
            (V : curveU1.toScheme.Opens) (hV : V = ⊤)
            (hle : V ≤ curveU1.ι ⁻¹ᵁ U) (s : O0Ring),
            ((hV ▸ AlgEquiv.refl : HodgeComputer.CechDeRham.Sec (curveU1.ι ≫ sC) V ≃ₐ[K] _).trans secEquivCurveU1Top)
              (HodgeComputer.CechDeRham.secPullback (f := curveU1.ι) rfl hle ((secEqAlgEquiv sC hU).symm (secEquivCurve0.symm s))) =
            algebraMap O0Ring R1 s := by
          intro U hU V hV hle s; subst hU; subst hV
          change secEquivCurveU1Top (HodgeComputer.CechDeRham.secPullback (f := curveU1.ι) rfl hle (secEquivCurve0.symm s)) = _
          rw [secEquivCurveU1Top_pullback hle, AlgEquiv.apply_symm_apply]
        exact hgen _ (curveC_inter_eq_0 (ρ ∘ (![(0 : Fin 1)] : Fin 1 → Fin covCurveU1.m)) (Fin.ext h0)) _ hI hle_pb s
      rw [hR, deRhamMap_id_apply, hL, deRhamMap_one_deRham1OfKaehler, kaehlerMap_toAlgHom_eq]
  have hcU1 : (HodgeComputer.CechDeRham.cechDeRhamBicomplex (curveU1.ι ≫ sC) covCurveU1).totD 1 cU1 = 0 := by
    rw [← hcochain]
    have hcomm := (HodgeComputer.CechDeRham.pullbackChainMap (f := curveU1.ι) rfl covCurveU1 covCurveC ρ hρ).comm_apply 1
      (curveC_global_oneForm_cochain ω₀ ωInf)
    have hclosed : (HodgeComputer.CechDeRham.cechDeRhamComplex sC covCurveC).d 1 (curveC_global_oneForm_cochain ω₀ ωInf) = 0 :=
      curveC_global_oneForm_cochain_closed ω₀ ωInf hglue
    change (HodgeComputer.CechDeRham.cechDeRhamComplex (curveU1.ι ≫ sC) covCurveU1).d 1
      ((HodgeComputer.CechDeRham.pullbackChainMap (f := curveU1.ι) rfl covCurveU1 covCurveC ρ hρ).f 1
        (curveC_global_oneForm_cochain ω₀ ωInf)) = 0
    rw [hcomm, hclosed, map_zero]
  refine ⟨hcU1, ?_⟩
  rw [HodgeComputer.CechDeRham.H_dR_pullback_eq_pullbackChainMap (f := curveU1.ι) rfl hU1 hC covCurveU1 covCurveC ρ hρ 1]
  simp only [curveC_global_oneForm_class, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]
  refine congrArg (HodgeComputer.CechDeRham.H_dR_equiv (curveU1.ι ≫ sC) hU1 covCurveU1 1) ?_
  exact (HodgeComputer.CechDeRham.KChainMap.mapH_mkH (HodgeComputer.CechDeRham.pullbackChainMap (f := curveU1.ι) rfl covCurveU1 covCurveC ρ hρ) 1
    (curveC_global_oneForm_cochain ω₀ ωInf) (curveC_global_oneForm_cochain_closed ω₀ ωInf hglue)).trans
    ((HodgeComputer.CechDeRham.KComplex.mkH_eq_mkH_iff (HodgeComputer.CechDeRham.cechDeRhamComplex (curveU1.ι ≫ sC) covCurveU1) 1 _ _ _ _).mpr
      (by
        let cU1' : (HodgeComputer.CechDeRham.cechDeRhamComplex (curveU1.ι ≫ sC) covCurveU1).obj 1 := cU1
        have hsub0 : (HodgeComputer.CechDeRham.pullbackChainMap (f := curveU1.ι) rfl covCurveU1 covCurveC ρ hρ).f 1
            (curveC_global_oneForm_cochain ω₀ ωInf) - cU1' = 0 := by
          rw [show (HodgeComputer.CechDeRham.pullbackChainMap (f := curveU1.ι) rfl covCurveU1 covCurveC ρ hρ).f 1
            (curveC_global_oneForm_cochain ω₀ ωInf) = cU1' from hcochain, sub_self]
        exact hsub0.symm ▸ Submodule.zero_mem _))

end CurveU1PbEqProof

end FptGlobalOneForm

end

open FptNormContactSeed FptNormContactMap FptGlobalOneForm CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

theorem solution
    (hC : Nonempty (HodgeComputer.CechDeRham.FinAffineCover curveC))
    (hU1 : Nonempty (HodgeComputer.CechDeRham.FinAffineCover curveU1.toScheme))
    (ω₀ : KaehlerDifferential K O0Ring) (ωInf : KaehlerDifferential K OInfRing)
    (hglue : KaehlerDifferential.map K K O0Ring LGamma ω₀ =
      HodgeComputer.CechDeRham.kaehlerMap lGammaAlgEquivInf.symm.toAlgHom (KaehlerDifferential.map K K OInfRing LGammaInf ωInf)) :
    let hI : covCurveU1.inter (![(0 : Fin 1)] : Fin 1 → Fin 1) = ⊤ := by
      apply Opens.ext; ext z
      change z ∈ HodgeComputer.CechDeRham.opensInter covCurveU1.open_ (![(0 : Fin 1)] : Fin 1 → Fin 1) ↔
        z ∈ (⊤ : curveU1.toScheme.Opens)
      simp [HodgeComputer.CechDeRham.mem_opensInter, covCurveU1]
    let eU1 : HodgeComputer.CechDeRham.Sec (curveU1.ι ≫ sC) (covCurveU1.inter (![(0 : Fin 1)] : Fin 1 → Fin 1)) ≃ₐ[K] R1 :=
      (hI ▸ AlgEquiv.refl : HodgeComputer.CechDeRham.Sec (curveU1.ι ≫ sC) (covCurveU1.inter (![(0 : Fin 1)] : Fin 1 → Fin 1)) ≃ₐ[K]
        HodgeComputer.CechDeRham.Sec (curveU1.ι ≫ sC) ⊤).trans secEquivCurveU1Top
    haveI : curveU1.toScheme.IsSeparated :=
      ⟨by rw [← Limits.terminal.comp_from curveU1.ι]; infer_instance⟩
    let cU1 : (HodgeComputer.CechDeRham.cechDeRhamBicomplex (curveU1.ι ≫ sC) covCurveU1).totObj 1 := fun p q _ =>
      match p, q with
      | 1, 0 => fun (α : Fin 1 → Fin 1) =>
          have hα : α = ![(0 : Fin 1)] := by funext m; fin_cases m; exact Subsingleton.elim _ _
          hα ▸ HodgeComputer.CechDeRham.deRhamMap eU1.symm.toAlgHom 1
            (deRham1OfKaehler (KaehlerDifferential.map K K O0Ring R1 ω₀))
      | _, _ => 0
    ∃ hcU1 : (HodgeComputer.CechDeRham.cechDeRhamBicomplex (curveU1.ι ≫ sC) covCurveU1).totD 1 cU1 = 0,
      HodgeComputer.CechDeRham.H_dR_pullback (f := curveU1.ι) (sX := curveU1.ι ≫ sC) (sY := sC) rfl hU1 hC 1
        (curveC_global_oneForm_class hC ω₀ ωInf hglue) =
      HodgeComputer.CechDeRham.H_dR_equiv (curveU1.ι ≫ sC) hU1 covCurveU1 1
        ((HodgeComputer.CechDeRham.cechDeRhamComplex (curveU1.ι ≫ sC) covCurveU1).mkH 1 cU1 hcU1) :=
  FptGlobalOneForm.curveU1_pullback_global_oneForm_eq hC hU1 ω₀ ωInf hglue
