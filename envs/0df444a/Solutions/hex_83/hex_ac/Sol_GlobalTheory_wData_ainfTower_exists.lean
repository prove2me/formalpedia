-- Prove2me | solution 1 for GlobalTheory.wData_ainfTower_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T16:58:48.301576+00:00
-- url     : https://prove2.me/submissions/92eaba87-9cef-4df6-989d-231876d68d32

import Mathlib
import Definitions.hex_0c.hex_c7.Def_ReciprocityTheory_DualLattices_TowerZeroSurjective
import Definitions.hex_f4.hex_79.Def_ReciprocityTheory_DualLattices_LinPairStatement
import Definitions.hex_59.hex_e7.Def_ReciprocityTheory_DualLattices_SubMemOfCompat
import Definitions.hex_ac.hex_23.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_LePreimageOfNil
import Definitions.hex_de.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ModPToValuationResidueFieldSurjective
import Theorems.hex_15.hex_0b.Thm_GlobalTheory_WdAinf_ann_p
import Theorems.hex_69.hex_1a.Thm_GlobalTheory_WdAinf_nil_ker
import Theorems.hex_63.hex_ba.Thm_GlobalTheory_WdAinf_LK_localHom
import Theorems.hex_12.hex_d7.Thm_GlobalTheory_WdAinf_LK_max
import Theorems.hex_95.hex_80.Thm_ReciprocityTheory_PGsh_a0
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct IsLocalRing Matrix CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.PGsh ReciprocityTheory.PGsh.Up ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Be2 ReciprocityTheory.ChartRestriction.G.Chart
open scoped CategoryTheory.Obj CategoryTheory.MonObj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
  (∀ (p : ℕ) [Fact p.Prime] {C : Type} [Field C] [IsAlgClosed C] [CharZero C] {v : Valuation C NNReal} (O : Type) [CommRing O] [Algebra O C]
    [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] (hv : v.Integers O) (ε : PreTilt O p)
    (hε : IsPrimitiveRoot (((frobeniusEquiv (PreTilt O p) p).symm ε).untilt) p) (ϖ : PreTilt O p), ϖ.untilt = (p : O) →
    ∀ (W : Type) [CommRing W] (pr : Ainf.A p O →+* W), Function.Surjective pr →
    RingHom.ker pr = Ideal.span {(p : Ainf.A p O) ^ 2, WittVector.teichmuller p ϖ} →
    (∀ w : W, ∃ c : PreTilt O p, ∃ c' : W, w = pr (WittVector.teichmuller p c) + p * c') ∧
    (∀ (n : ℕ) (a : Fin n → PreTilt O p), ∑ j, pr (WittVector.teichmuller p (a j)) = pr (WittVector.teichmuller p (∑ j, a j)) +
      p * pr (WittVector.teichmuller p (MvPolynomial.eval₂ (Int.castRingHom (PreTilt O p)) (fun j => (frobeniusEquiv (PreTilt O p) p).symm (a j)) (wS p n)))) ∧
    (∀ c : PreTilt O p, WittVector.fontaineTheta O p (WittVector.teichmuller p c) ∈ Ideal.span {(p : O)} → pr (WittVector.teichmuller p c) = 0)) →
  (∀ (p : ℕ) [Fact p.Prime] {C : Type} [Field C] [IsAlgClosed C] [CharZero C] {v : Valuation C NNReal} (O : Type) [CommRing O] [Algebra O C]
    [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] (hv : v.Integers O) (ε : PreTilt O p)
    (hε : IsPrimitiveRoot (((frobeniusEquiv (PreTilt O p) p).symm ε).untilt) p),
    ∃ (K : LAlg (Ainf.R0 p O ε)) (wd : WData (Ainf.ainfTowerL p O hv ε hε) K), IsNilOver wd.ρW ∧ maximalIdeal (K : Type) = ⊥ ∧
      IsLocalHom (algebraMap (Ainf.R0 p O ε) (K : Type))) := by
  intro H p _ C _ _ _ v O _ _ _ _ hv ε hε
  obtain ⟨⟨ϖ, hϖ⟩, -⟩ := a0 p C v O hv
  obtain ⟨h1, h2, h3⟩ := H p O hv ε hε ϖ hϖ (WdAinf.WRing p O ϖ) (Ideal.Quotient.mk _)
    Ideal.Quotient.mk_surjective Ideal.mk_ker
  obtain ⟨u, hu⟩ := WdAinf.xi_img p O hv ε hε ϖ hϖ
  refine ⟨WdAinf.LK p O hv ε hε,
    { W := WdAinf.LW p O hv ε hε ϖ hϖ
      ρW := (WdAinf.rho1L p O hv ε hε).comp (WdAinf.piWL p O hv ε hε ϖ hϖ)
      ρ1 := WdAinf.rho1L p O hv ε hε
      ψ := WdAinf.psiL p O hv ε hε ϖ hϖ
      πW := WdAinf.piWL p O hv ε hε ϖ hϖ
      πW_surj := WdAinf.piW_surj p O hv ϖ hϖ
      ρW_eq := rfl
      p_sq := WdAinf.p_sq p O ϖ
      ker_πW := WdAinf.ker_piW p O hv ϖ hϖ
      ann_p := WdAinf.ann_p p O hv ϖ hϖ
      compat := fun a => by
        obtain ⟨a0, rfl⟩ := Ideal.Quotient.mk_surjective a
        obtain ⟨a1, rfl⟩ := Ideal.Quotient.mk_surjective a0
        rfl
      b := Units.map (Ideal.Quotient.mk (Ideal.span {(p : Ainf.A p O) ^ 2,
        WittVector.teichmuller p ϖ})).toMonoidHom u
      ξ_img := hu
      Rb := PreTilt O p
      T := (Ideal.Quotient.mk (Ideal.span {(p : Ainf.A p O) ^ 2,
        WittVector.teichmuller p ϖ})).toMonoidHom.comp (WittVector.teichmuller p)
      decomp := h1
      witt_add := h2
      T_kill := fun c hc => h3 c (by
        have hc' : Ideal.Quotient.mk (Ideal.span {(p : O) ^ (0 + 1)})
          (WittVector.fontaineTheta O p (WittVector.teichmuller p c)) = 0 := hc
        rwa [Ideal.Quotient.eq_zero_iff_mem, zero_add, pow_one] at hc') },
    ⟨(WdAinf.modPToValuationResidueField_surjective p O hv).comp (WdAinf.piW_surj p O hv ϖ hϖ),
      fun w hw => WdAinf.nil_ker p O hv ϖ hϖ w hw⟩,
    WdAinf.LK_max p O hv ε hε, WdAinf.LK_localHom p O hv ε hε⟩
end GlobalTheory
