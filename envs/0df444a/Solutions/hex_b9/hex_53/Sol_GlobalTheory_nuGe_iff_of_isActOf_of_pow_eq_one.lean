-- Prove2me | solution 1 for GlobalTheory.nuGe_iff_of_isActOf_of_pow_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:55:57.687176+00:00
-- url     : https://prove2.me/submissions/5402099e-3210-42cc-b042-4d91d54e615e

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_46.hex_50.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdFam
import Definitions.hex_1a.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TWMain
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_46.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_QuadraticAlgebraValuation
import Definitions.hex_5e.hex_7e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PeriodicValuation
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_9d.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ThetaGrpActIterateEqOfPowEqOne
import Definitions.hex_85.hex_27.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_NuGeIffOfIsActOfOfPowEqOne
import Theorems.hex_e4.hex_3e.Thm_GlobalTheory_ThetaNu_exists_isActOf
import Theorems.hex_95.hex_04.Thm_GlobalTheory_thetaGrp_act_iterate_eq_of_pow_eq_one
import Theorems.hex_08.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_PeriodicValuation_all_of_periodic
import Theorems.hex_72.hex_0c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_isSmul_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory
open ThetaNu
namespace GlobalTheory
theorem _root_.solution : Laws → TWStatement → ∀ (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] (ϖ : V), Irreducible ϖ → ∀ (E : Type) [Field E] [NumberField E] [NumberField.IsCMField E] (H : Geo.Tor.Host E) (t₀ : Geo.Tor.SAB H (Spec (CommRingCat.of V))) (P : Geo.Tor.PELUnif (maximalIdeal V) t₀), P.TorsionIso → Geo.Tor.ExpBijF P.U.toUnifPre → ∀ (Q : P.D.toPre.X → ℤ), QForm.IsQ P.D.toPre ϖ Q → ∀ (F : Type) [Field F] [IsAlgClosed F] [Algebra (FractionRing V) F] (v : AddValuation F (WithTop ℚ)), ValOver ϖ F v → ∀ (k : ℕ), 1 ≤ k → ∀ (w : LB.Iso (P.A.L.pull P.U.gen.hom.left) (P.U.LG.L.pull (pullback.fst t₀.G.hom (jK V)))), w.IsGen → ∀ (θ : ThetaGrp P.A.A P.A.L (k : ℤ) (TFK (R := V) F)) (n : ℕ), 1 ≤ n → θ.pt ^ k = 1 → θ.pt ^ n = 1 → LB.Gen.Corr P.A.L _ _ _ _ (Out.powGen P.A.A P.A.L (k : ℤ) θ n) (LB.oneGen P.A.L) → ∀ (t t' : LB.Sec (LPow P.A.A P.A.L (k : ℤ) (TFK (R := V) F))) (s s' : Fam P.D.toPre F k), P.U.ExpandsF F k w t s → P.U.ExpandsF F k w t' s' → IsActOf P.A.A P.A.L (k : ℤ) θ t t' → ∀ r : ℚ, NuGe P.D Q F v k s r ↔ NuGe P.D Q F v k s' r := by
  intro hLaws hTW V _ _ _ ϖ hϖ E _ _ _ H t₀ P hTI hEB Q hQ F _ _ _ v hv k hk w hw θ n hn hθk hθn hc t t' s s' hs hs'
    hact r

  obtain ⟨f, hf, hsurj, -⟩ := hTI F k hk
  obtain ⟨p, hp⟩ := hsurj θ.pt hθk
  have hpt := (hf p θ.pt).2 hp.symm
  unfold Geo.Tor.PELUnif.ToA QkToAkU QkToAk at hpt
  obtain ⟨w₁, hw₁, hΦ⟩ := (hpt w hw).2 θ rfl

  obtain ⟨c, hTWc⟩ := hTW V ϖ hϖ P.D Q hQ F v hv k hk p w₁ hw₁ 1 one_ne_zero
  have step : ∀ (u u' : LB.Sec (LPow P.A.A P.A.L (k : ℤ) (TFK (R := V) F))) (e e' : Fam P.D.toPre F k),
      P.U.ExpandsF F k w u e → P.U.ExpandsF F k w u' e' → IsActOf P.A.A P.A.L (k : ℤ) θ u u' →
      ∀ q : ℚ, NuGe P.D Q F v k e q ↔ NuGe P.D Q F v k e' (q + c) := fun u u' e e' he he' ha q =>
    hTWc e e' e' (hΦ u u' e e' he he' ha) ((ReciprocityTheory.ChartRestriction.G.DVR.isSmul_iff 1 e' e').2 (one_smul F e').symm) q

  have hL : P.A.L.IsLB := P.A.isLB
  choose g hg using fun u => exists_isActOf hL θ u
  have horb : ∀ m : ℕ, IsActOf P.A.A P.A.L (k : ℤ) θ (g^[m] t) (g^[m + 1] t) := fun m => by
    rw [Function.iterate_succ_apply']
    exact hg _
  have hexp := hEB F k hk w hw
  choose e he using fun m : ℕ => (hexp.1 (g^[m] t)).exists
  have hshift : ∀ (m : ℕ) (q : ℚ), NuGe P.D Q F v k (e 0) q ↔ NuGe P.D Q F v k (e m) (q + m * c) := by
    intro m
    induction m with
    | zero => intro q; simp
    | succ m ih =>
      intro q
      rw [ih q, step _ _ _ _ (he m) (he (m + 1)) (horb m)]
      push_cast
      ring_nf

  have hback : g^[n] t = t := by
    have hf := thetaGrp_act_iterate_eq_of_pow_eq_one _ P.A.A P.A.L hL (k : ℤ) (TFK (R := V) F) θ n hθn hc
      (fun i => g^[i] t) (fun i => by simpa using horb i)
    generalize hu : g^[n] t = u at hf
    simp only [Fin.val_last, Fin.val_zero, hu, Function.iterate_zero, id] at hf
    obtain ⟨uf, uc⟩ := u
    obtain ⟨tf, tc⟩ := t
    obtain rfl : uf = tf := funext hf
    rfl
  have he0 : e 0 = s := (hexp.1 t).unique (he 0) hs
  have hen : e n = s := (hexp.1 t).unique (by rw [← hback]; exact he n) hs
  have hper : ∀ q : ℚ, NuGe P.D Q F v k s q ↔ NuGe P.D Q F v k s (q + n * c) := by
    intro q
    rw [← he0, hshift n q, he0, hen]

  have hmono : ∀ q q' : ℚ, q' ≤ q → NuGe P.D Q F v k s q → NuGe P.D Q F v k s q' := by
    intro q q' hqq h χ
    obtain ⟨m, a, σ, σF, h1, h2, h3⟩ := h χ
    exact ⟨m, a, σ, σF, h1, fun i => le_trans (WithTop.coe_le_coe.2 (by linarith)) (h2 i), h3⟩
  have hs's : NuGe P.D Q F v k s (r - c) ↔ NuGe P.D Q F v k s' r := by
    simpa using step t t' s s' hs hs' hact (r - c)
  rw [← hs's]
  by_cases hc0 : c = 0
  · simp [hc0]
  · have hd : (n : ℚ) * c ≠ 0 := mul_ne_zero (by exact_mod_cast (show n ≠ 0 by omega)) hc0
    exact ⟨fun h => PeriodicValuation.all_of_periodic hmono hd hper r _ h, fun h => PeriodicValuation.all_of_periodic hmono hd hper _ r h⟩
end GlobalTheory
