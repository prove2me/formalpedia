-- Prove2me | solution 1 for GlobalTheory.TwistFactorCompare.frame_iff_constOf
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:43:33.422733+00:00
-- url     : https://prove2.me/submissions/3da816d4-c8da-4142-bddf-3d1c1587efe2

import Mathlib
import Definitions.hex_ce.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaEqZeroOfReal
import Definitions.hex_b1.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsDetRoot
import Definitions.hex_d4.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBaseChangeFiniteAdeleRingEquiv
import Definitions.hex_b8.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinitePlaceIdempotentBaseChangeAdeles
import Definitions.hex_89.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeCharEqProdLocalComponentsApproximating
import Definitions.hex_c5.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIdeleExistsLocalApprox
import Definitions.hex_6a.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeCharEqOneOfTrivialFinitePartOne
import Definitions.hex_05.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstRelIffTwistFactorAt
import Theorems.hex_00.hex_63.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FrameConstantVectors_frameVec_ne_zero
import Theorems.hex_28.hex_bd.Thm_GlobalTheory_Ker_OmRat_actO_inv_cancel
import Theorems.hex_ce.hex_ca.Thm_GlobalTheory_TwistFactorCompare_isCanTheta_unique
import Theorems.hex_53.hex_53.Thm_GlobalTheory_TwistFactorCompare_om_subst
import Theorems.hex_8d.hex_6f.Thm_GlobalTheory_TwistFactorCompare_rat_eq_of_archM
import Theorems.hex_13.hex_4d.Thm_GlobalTheory_TwistFactorCompare_theta_eq_zero_of_real
import Theorems.hex_1e.hex_d3.Thm_GlobalTheory_TwistFactorCompare_vac_theta
import Theorems.hex_f7.hex_01.Thm_GlobalTheory_WeilVacMove_isTheta_smul
import Theorems.hex_9e.hex_0f.Thm_GlobalTheory_WeilVacMove_isTheta_sub
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false

section
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.TwistFactorCompare
section Const
open AlgebraicGeometry CategoryTheory NumberField ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT
open scoped TensorProduct
variable {D : D7}
variable {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E} {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l}
  {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ}
theorem frame_iff_const {U : Unf Xo c σ r} {V W : HSp D} {hr : W.rank = r} {dict : GA D W → Σ k, Frame (U.X k).Ψ r}
    {ι : Dw.La →ₗ[𝓞 D.host.E] (Fin W.rank → D.host.E)} {g : ℕ} {e : Fin g ≃ Σ τ : D.host.E →+* ℂ, Fin (Dw.mult τ)}
    {F : FamilyUnif Xo (σ.comp (IntermediateField.inclusion c.le).toRingHom) (fun j => relab c σ (e j).1)}
    {ik : U.Comp → Fin F.n} {φ : ∀ k, (F.Di (ik k)).La ≃ₗ[𝓞 D.host.E] (U.X k).Λ}
    {th : ∀ k, (U.X k).Ψ → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)}
    {x₀ : (D.host.E →+* ℂ) → Matrix (Fin r) (Fin r) ℂ} {ψ : AddChar (AF D.host.F) ℂ}
    {χV χW χV' χW' : (AE D)ˣ →* Circle} {om om' : GA D V × GA D W →* Module.End ℂ (WO V W → ℂ)} {vac : WO V W → ℂ}
    {cst cst' : GA D W → ℂ} (hΨ : ∀ k, (U.X k).Ψ.Nonempty) (hth : ∀ k τ, Formalism.MainNotions.StandardLattice.IsInfEmb τ.1 (th k τ))
    (ho : IsWeilDatumO ψ V W χV χW om) (ho' : IsWeilDatumO ψ V W χV' χW' om')
    (hv : IsThetaFunO ψ V W vac) (hv0 : vac ≠ 0)
    (hc : IndefiniteRowSideFullHecke.WeilTwistColumns.IsFrameConst U V W hr dict ι e F ik φ th x₀ om vac cst)
    (hc' : IndefiniteRowSideFullHecke.WeilTwistColumns.IsFrameConst U V W hr dict ι e F ik φ th x₀ om' vac cst') (h : GA D W) (a b : ℂ) :
    a • IndefiniteRowSideFullHecke.FrameConstantVectors.frameVec om' vac h = b • IndefiniteRowSideFullHecke.FrameConstantVectors.frameVec om vac h ↔ a * cst' h = b * cst h := by
  obtain ⟨γ, ⟨hγ, -⟩, hm, hx, Pm, Hm, θ, hP, hθ, hw⟩ := hc h
  obtain ⟨γ', ⟨hγ', -⟩, hm', hx', Pm', Hm', θ', hP', hθ', hw'⟩ := hc' h
  obtain rfl : γ = γ' := by
    obtain ⟨τ, hτ⟩ := hΨ (dict h).1
    have hd : (mat (dict h).2 ⟨τ, hτ⟩).det ≠ 0 := (hx ⟨τ, hτ⟩).1
    rw [hm, Matrix.det_mul] at hd
    have hu : IsUnit (x₀ τ) := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (right_ne_zero_of_mul hd))
    exact rat_eq_of_archM (hth _ ⟨τ, hτ⟩) hγ hγ' ((Matrix.reindex _ _).injective
      (hu.mul_right_cancel ((hm ⟨τ, hτ⟩).symm.trans (hm' ⟨τ, hτ⟩))))
  obtain rfl : Pm = Pm' := AddMonoidHom.ext fun x => funext fun j => (hP x j).trans (hP' x j).symm
  obtain ⟨rfl, rfl⟩ := isCanTheta_unique hθ hθ'
  have hs : ∀ {χ₁ χ₂ : (AE D)ˣ →* Circle} {o : GA D V × GA D W →* Module.End ℂ (WO V W → ℂ)},
      IsWeilDatumO ψ V W χ₁ χ₂ o → ∀ w,
        o (1, γ * h) vac w = IndefiniteRowSideFullHecke.FrameConstantVectors.frameVec o vac h (actO V W 1⁻¹ γ⁻¹ w) := fun {_ _ o} H w => by
    have : ((1, γ * h) : GA D V × GA D W) = (1, γ) * (1, h) := by rw [Prod.mk_mul_mk, one_mul]
    rw [this, map_mul, Module.End.mul_apply]
    exact om_subst H hγ (H.om_pres _ _ hv) w
  have h1 : a • IndefiniteRowSideFullHecke.FrameConstantVectors.frameVec om' vac h = b • IndefiniteRowSideFullHecke.FrameConstantVectors.frameVec om vac h ↔
      ∀ w, a * om' (1, γ * h) vac w = b * om (1, γ * h) vac w := by
    simp only [hs ho, hs ho']
    refine ⟨fun H w => congrFun H _, fun H => funext fun w => ?_⟩
    have := H (actO V W 1 γ w)
    have e1 := Ker.OmRat.actO_inv_cancel (1 : GA D V)⁻¹ γ⁻¹ w
    rw [inv_inv, inv_inv] at e1
    rwa [e1] at this
  rw [h1]
  constructor
  · intro H
    obtain ⟨w, hw0, hne⟩ : ∃ w, Ker.IsRealPt w ∧ om (1, γ * h) vac w ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact IndefiniteRowSideFullHecke.FrameConstantVectors.frameVec_ne_zero om hv0 (γ * h) (theta_eq_zero_of_real (ho.om_pres _ _ hv) hcon)
    have e1 := hw w hw0 _ fun _ _ => rfl
    have e2 := hw' w hw0 _ fun _ _ => rfl
    refine mul_right_cancel₀ (right_ne_zero_of_mul (e1 ▸ mul_ne_zero (Complex.exp_ne_zero _) hne)) ?_
    rw [mul_assoc, mul_assoc, ← e1, ← e2, mul_left_comm, H w, mul_left_comm]
  · intro H w
    have hz := theta_eq_zero_of_real (WeilVacMove.isTheta_sub
      (WeilVacMove.isTheta_smul a (ho'.om_pres (1, γ * h) _ hv)) (WeilVacMove.isTheta_smul b (ho.om_pres (1, γ * h) _ hv)))
      fun u hu => by
        have e1 := hw u hu _ fun _ _ => rfl
        have e2 := hw' u hu _ fun _ _ => rfl
        rw [Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        refine (mul_eq_zero.1 ?_).resolve_left (Complex.exp_ne_zero (Real.pi / 2 * ∑ b, hermForm Hm
          (fun j => IndefiniteRowSideFullHecke.WeilTwistColumns.perReal (U.X (dict h).1) (dict h).2 (IndefiniteRowSideFullHecke.WeilTwistColumns.colAt hr (th (dict h).1) u b)
            (relab c σ (e j).1) (e j).2)
          (fun j => IndefiniteRowSideFullHecke.WeilTwistColumns.perReal (U.X (dict h).1) (dict h).2 (IndefiniteRowSideFullHecke.WeilTwistColumns.colAt hr (th (dict h).1) u b)
            (relab c σ (e j).1) (e j).2)))
        rw [mul_sub, mul_left_comm, e2, mul_left_comm _ b, e1, ← mul_assoc, ← mul_assoc, H, sub_self]
    exact sub_eq_zero.1 (congrFun hz w)
end Const
end GlobalTheory.TwistFactorCompare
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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TwistFactorCompare
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT
open GlobalTheory.IndefiniteRowSideFullHecke
open scoped TensorProduct
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : Formalism.L2.DIV.FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (i : Fin D.R.m)
variable {R i}
variable {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E} {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l}
  {c : Coeff l} {σ : c.F →+* ℂ}
  {U : Unf Xo c σ D.R.r} {dict : GA D (Wc D i) → Σ k, Frame (U.X k).Ψ D.R.r}
  {ι : Dw.La →ₗ[𝓞 D.host.E] (Fin (Wc D i).rank → D.host.E)} {g : ℕ}
  {e : Fin g ≃ Σ τ : D.host.E →+* ℂ, Fin (Dw.mult τ)}
  {F : FamilyUnif Xo (σ.comp (IntermediateField.inclusion c.le).toRingHom) (fun j => relab c σ (e j).1)}
  {ik : U.Comp → Fin F.n} {φ : ∀ k, (F.Di (ik k)).La ≃ₗ[𝓞 D.host.E] (U.X k).Λ}
  {th : ∀ k, (U.X k).Ψ → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)}
  {x₀ : (D.host.E →+* ℂ) → Matrix (Fin D.R.r) (Fin D.R.r) ℂ}
  {dδ : T0 → DeltaDat Xo c (Vc D i).rank}
  {U₂ : ∀ t, Unf (dδ t).Xo₂ (dδ t).c₂ (σ.comp ((dδ t).eF.symm : (dδ t).c₂.F →+* c.F)) D.R.r}
  {dict₂ : ∀ t, GA D (Wc D i) → Σ k, Frame ((U₂ t).X k).Ψ D.R.r}
  {xi : T0 → (Af D.host.F ⊗[D.host.F] D.host.E)ˣ →* ℂˣ}
theorem solution (hT : WeilTwistColumns.Ties R i U dict ι e F ik φ th x₀ dδ U₂ dict₂ xi) {t t' : T0}
    {cst cst' : GA D (Wc D i) → ℂ} (hc : WeilTwistColumns.IsConstOf R i U dict ι e F ik φ th x₀ t cst)
    (hc' : WeilTwistColumns.IsConstOf R i U dict ι e F ik φ th x₀ t' cst') (h : GA D (Wc D i)) (a b : ℂ) :
    a • FrameConstantVectors.frameVec (R.ωP i t') (R.vacP i) h = b • FrameConstantVectors.frameVec (R.ωP i t) (R.vacP i) h ↔
      a * cst' h = b * cst h := by
  obtain ⟨-, hω, hv, -, -, hΨ, hth, -⟩ := hT
  exact frame_iff_const (fun k => ⟨_, (hΨ k _).2 ⟨D.eTau.symm 1, rfl⟩⟩) hth (hω i t) (hω i t')
    (vac_theta hv i).1 (vac_theta hv i).2 hc hc' h a b
