-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.DVR.sq_at_c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T21:17:12.590975+00:00
-- url     : https://prove2.me/submissions/cab4a875-fb5b-4ed4-820e-2ee4fcd257af

import Definitions.hex_32.hex_09.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_XValuePf
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_fe.hex_0c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullFEPf
import Theorems.hex_7a.hex_d8.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_X_value__3c0cde020119
import Theorems.hex_2c.hex_ca.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_prod_sum__19c72914c5cb
import Theorems.hex_ab.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_DVR_comp_cP
import Theorems.hex_e6.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen
import Theorems.hex_ad.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_powGen_isGen
import Theorems.hex_ca.hex_06.Thm_ReciprocityTheory_ChartRestriction_G_DVR_ppow
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_3c.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_DVR_val_pow
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_1e.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_inv
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.DVR
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R}
variable {O : Type} [CommRing O] [StarRing O] [Module O D.X]
namespace ReciprocityTheory.ChartRestriction.G.DVR
theorem _root_.solution (hG : GlobalFnsSt) (hB : D.TauBimult) (oa : D.OAct O) (w0 : O) (hw : TraceFormTwistIso D oa w0) (a : O) (N : ℕ)
    (hN : a * star a = ((N + 1 : ℕ) : O))
    (s : LB.Gen (LB.LinComb D.P.L (K := Fin 3) ![(𝟙 D.P.A : D.P.A ⟶ D.P.A).left, (oa.onB.act a).left,
      (1 : D.P.A ⟶ D.P.A).left] ![(N + 1 : ℕ), -1, -(N : ℤ)])) (hs : s.IsGen)
    (s₁ : ∀ (T : Over (Sp R)) (z : T.left) (J), Good D.P.L z J → val s (1 : T ⟶ D.P.A).left z J = 1)
    {T : Over (Sp R)} (κ : T ⟶ TK R) {z : T.left} {J} (hJ : Good D.P.L z J) (mu : D.X) :
    val s (cP D T mu).left z J * val D.rigK κ.left z J ^ N =
      (val (D.psi mu) κ.left z J)⁻¹ ^ (N + 1) * val (D.psi (a • mu)) κ.left z J := by
  obtain ⟨X, hX, vX⟩ := exists_gen D.P.isLB (K' := Fin 2) (φ' := ![𝟙 D.P.A.left, (oa.onB.act a).left])
    (ε' := ![((1 * (N + 1) : ℕ) : ℤ), -((1 : ℕ) : ℤ)]) (fun U _ h => by
      refine (prod_sum₂ (K := Fin 3) (K' := PUnit) (U := U) _ (Fin.prod_univ_three _)
        (ppow _ _ N (c := h (1 : D.P.A ⟶ D.P.A).left) ((Fintype.prod_unique _).trans (zpow_one _)))).trans ?_
      rw [Fin.prod_univ_two]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_zpow, ofMul_pow, Sum.elim_inl, Matrix.cons_val, Over.id_left, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      push_cast
      module)
    (LB.mulGen D.P.L _ _ _ _ s (GeneratorPullback.powGen D.P.L _ _ (LB.pullGen D.P.L (fun _ : PUnit => eSec D.P.A) (fun _ => 1) D.rig
      D.P.A.hom) N)) (mulGen_isGen _ _ _ _ _ _ _ hs (powGen_isGen _ _ _ _ (pullGen_isGen _ _ _ _ D.rig_gen _) _))
  have vX' : ∀ (Z : Scheme.{0}) (r : Z ⟶ D.P.A.left) (z : Z) (J), Good D.P.L z J → val X r z J = val s r z J *
      val (L := D.P.L) (φ := fun _ : PUnit => eSec D.P.A) (ε := fun _ => 1) D.rig (r ≫ D.P.A.hom) z J ^ N :=
    fun Z r z J hJ => by rw [vX Z r z J hJ, val_mul hJ, val_pow, val_pull hJ]
  have H := X_value' hG hB oa w0 hw a (N + 1) hN (Nat.succ_pos N) 1 X hX (corr_of_val D.P.isLB fun y I hI => by
    have e₁ : (1 : 𝟙_ (Over (Sp R)) ⟶ D.P.A).left = eSec D.P.A := Category.id_comp _
    have e₂ := s₁ (𝟙_ _) y I hI
    rw [e₁] at e₂
    rw [val_pull hI, Category.id_comp, vX' _ _ y I hI, e₂, show eSec D.P.A ≫ D.P.A.hom = 𝟙 _ from Over.w η[D.P.A],
      _root_.one_mul]
    exact ((val_pow _ _ _ _ _).trans (by simp)).symm) mu
  have e := val_corr hJ H κ.left
  rw [val_pull hJ, val_mul hJ, val_pow, val_pow, val_inv, pow_one] at e
  have e₃ : κ.left ≫ ptK (D.c mu) = (cP D T mu).left := congrArg (fun q => q.left) (comp_cP D κ mu)
  rw [e₃, vX' _ _ z J hJ, Over.w, _root_.one_mul] at e
  refine Eq.trans (congrArg₂ (· * ·) rfl (congrArg (· ^ N) ?_)) e
  exact (val_pull hJ _ _ _).trans (congrArg (fun q => val _ q z J) (Over.w κ))
end ReciprocityTheory.ChartRestriction.G.DVR
