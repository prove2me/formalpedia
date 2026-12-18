-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_11_3_1_p01
-- status  : ACCEPTED   (prove)
-- author  : @soup
-- created : 2026-12-18T06:37:31.738656+00:00
-- url     : https://prove2.me/submissions/b1a1f3b4-3d19-42b3-930c-f3c322130441

import Mathlib
import Definitions.hex_cc.hex_4a.Def_RamanujanLostNotebook_PartII_ch11_ch11Bezout
import Definitions.hex_15.hex_87.Def_RamanujanLostNotebook_PartII_ch11_ch11EReps
import Definitions.hex_83.hex_de.Def_RamanujanLostNotebook_PartII_ch11_ch11ETerm
import Definitions.hex_ae.hex_ac.Def_RamanujanLostNotebook_PartII_ch11_ch11EWeight
import Definitions.hex_91.hex_9a.Def_RamanujanLostNotebook_PartII_ch11_ch11G
import Definitions.hex_c9.hex_30.Def_RamanujanLostNotebook_PartII_ch11_ch11GValid
import Definitions.hex_be.hex_df.Def_RamanujanLostNotebook_PartII_ch11_ch11Inv
import Definitions.hex_e1.hex_6b.Def_RamanujanLostNotebook_PartII_ch11_ch11Inverse
import Definitions.hex_00.hex_94.Def_RamanujanLostNotebook_PartII_ch11_ch11QTrunc
import Definitions.hex_35.hex_a1.Def_RamanujanLostNotebook_PartII_ch11_ch11QuotCoeff
import Definitions.hex_c4.hex_ea.Def_RamanujanLostNotebook_PartII_ch11_ch11Sigma
open scoped BigOperators Topology
open Filter

open RamanujanLostNotebook.PartII

noncomputable section
open UpperHalfPlane hiding I
open ModularForm ModularGroup EisensteinSeries Matrix Complex Function SlashInvariantForm
open scoped MatrixGroups Manifold Real

local notation "q" => Periodic.qParam 1
local notation "Q" => cuspFunction 1 E₄
local notation "Δ" => CuspForm.discriminant

-- Taylor series at the cusp, also for germs not defined on the entire q-disc.
private def jet (f : ℂ → ℂ) : PowerSeries ℂ :=
  .mk fun n => (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0

private lemma jet_zero (f : ℂ → ℂ) : (jet f).coeff 0 = f 0 := by
  simp [jet, -PowerSeries.coeff_zero_eq_constantCoeff]

private lemma jet_mul {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    jet (f * g) = jet f * jet g := by
  ext n
  simp only [jet, PowerSeries.coeff_mk, iteratedDeriv_mul hf.contDiffAt hg.contDiffAt,
    Finset.mul_sum, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Nat.cast_choose _ (by grind)]
  field_simp [Nat.factorial_ne_zero]

private lemma jet_sub {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    jet (f - g) = jet f - jet g := by
  ext n
  simp only [jet, map_sub, PowerSeries.coeff_mk, iteratedDeriv_sub hf.contDiffAt hg.contDiffAt,
    mul_sub]

private lemma jet_shift {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    (jet (id * f)).coeff (n+1) = (jet f).coeff n := by
  have hi : jet id = PowerSeries.X := by
    ext i
    simp only [jet, PowerSeries.coeff_mk, PowerSeries.coeff_X, iteratedDeriv_id]
    split_ifs <;> simp_all
  rw [jet_mul analyticAt_id hf, hi, PowerSeries.coeff_succ_X_mul]

private lemma slope_analytic {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    AnalyticAt ℂ (dslope f 0) 0 := by
  have hs : {x | AnalyticAt ℂ f x} ∈ 𝓝 0 := hf.eventually_analyticAt
  exact DifferentiableOn.analyticAt ((Complex.differentiableOn_dslope hs).mpr
    fun _ hx => (AnalyticAt.differentiableAt hx).differentiableWithinAt) hs

private lemma slope_eq {f : ℂ → ℂ} (h : f 0 = 0) : id * dslope f 0 = f := by
  funext x
  simpa [h] using sub_smul_dslope f 0 x

private lemma Qanalytic : AnalyticAt ℂ Q 0 :=
  ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos one_mem_strictPeriods_SL

private lemma Qzero : Q 0 = 1 :=
  (jet_zero Q).symm.trans (E_qExpansion_coeff_zero _ ⟨2, rfl⟩)

private def intoPS : Polynomial ℤ →+* PowerSeries ℂ :=
  (PowerSeries.map (Int.castRingHom ℂ)).comp Polynomial.coeToPowerSeries.ringHom

private lemma intoPS_coeff (p : Polynomial ℤ) (m : ℕ) :
    (intoPS p).coeff m = (p.coeff m : ℂ) := by
  simp [intoPS, PowerSeries.coeff_map]

private lemma Qtrunc_coeff (n m : ℕ) (hm : m ≤ n) :
    (intoPS (ch11QTrunc n)).coeff m = (jet Q).coeff m := by
  rw [intoPS_coeff, show jet Q = qExpansion 1 E₄ from rfl,
    E_qExpansion_coeff _ ⟨2, rfl⟩, ch11QTrunc, Polynomial.coeff_add,
    show (240 : Polynomial ℤ) = ↑(240 : ℕ) by norm_num, Polynomial.coeff_natCast_mul,
    Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_Icc,
    Polynomial.coeff_one, hm, and_true]
  by_cases h : m = 0
  · simp [h]
  · have h1 : 1 ≤ m := by omega
    norm_num [h, h1, ch11Sigma, ArithmeticFunction.sigma_apply,
      show bernoulli 4 = -1 / 30 by decide +kernel]

private lemma inv_coeff (n : ℕ) :
    (jet Q⁻¹).coeff n = (ch11QuotCoeff 1 (ch11QTrunc n) n : ℂ) := by
  let A := intoPS (ch11QTrunc n)
  let B := intoPS (ch11Inv (ch11QTrunc n) n)
  have he : jet Q * jet Q⁻¹ = 1 := by
    rw [← jet_mul Qanalytic (Qanalytic.inv (by rw [Qzero]; exact one_ne_zero))]
    have h : Q * Q⁻¹ =ᶠ[𝓝 0] fun _ => 1 :=
      (Qanalytic.continuousAt.eventually_ne (by rw [Qzero]; exact one_ne_zero)).mono
        fun _ hx => mul_inv_cancel₀ hx
    ext m
    simp only [jet, PowerSeries.coeff_mk, h.iteratedDeriv_eq m, iteratedDeriv_const,
      PowerSeries.coeff_one]
    split <;> simp_all
  have ha : PowerSeries.X ^ (n+1) ∣ A - jet Q := by
    exact PowerSeries.X_pow_dvd_iff.mpr fun i hi => by
      rw [map_sub, Qtrunc_coeff _ _ (by omega), sub_self]
  have hx : PowerSeries.X ∣ 1 - A := by
    rw [PowerSeries.X_dvd_iff, map_sub, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff,
      Qtrunc_coeff _ _ (Nat.zero_le _), jet_zero, Qzero, sub_self]
  have hb : A * B = 1 - (1 - A) ^ (n+1) := by
    simp only [B, ch11Inv, map_sum, map_pow, map_sub, map_one]
    simpa [A] using mul_neg_geom_sum (1 - A) (n+1)
  have hd : PowerSeries.X ^ (n+1) ∣ jet Q⁻¹ - B := by
    rw [show jet Q⁻¹ - B = ((1 - A) ^ (n+1) + (A - jet Q) * B) * jet Q⁻¹ by
      linear_combination B * he - jet Q⁻¹ * hb]
    exact dvd_mul_of_dvd_left (dvd_add (pow_dvd_pow_of_dvd hx _) (dvd_mul_of_dvd_left ha _)) _
  have h := PowerSeries.X_pow_dvd_iff.mp hd n n.lt_succ_self
  simpa only [map_sub, sub_eq_zero, B, intoPS_coeff, ch11QuotCoeff, one_mul] using h

private lemma sl {k : ℤ} {F : Type*} [FunLike F ℍ ℂ] [SlashInvariantFormClass F 𝒮ℒ k]
    (f : F) (γ : SL(2, ℤ)) : (f : ℍ → ℂ) ∣[k] γ = f :=
  slash_action_eqn f _ ⟨γ, rfl⟩

private lemma Qparam (z : ℍ) : Q (q z) = E₄ z :=
  SlashInvariantFormClass.eq_cuspFunction E₄ z one_mem_strictPeriods_SL one_ne_zero

private lemma Qrho : E₄ ρ = 0 := by
  have h := (slash_action_eq'_iff _ _ _ _).mp (congrFun (sl E₄ (S * T)) ρ)
  rw [stabilizer_ρ.mpr (by simp)] at h
  have hne : ((ρ : ℂ) + 1) ^ 4 ≠ 1 := by
    have h4 : ((ρ : ℂ) + 1) ^ 4 = -(ρ : ℂ) - 1 := by
      linear_combination ((ρ : ℂ)^2 + 3*ρ + 2) * ρ_sq
    rw [h4]
    intro e
    have := congrArg Complex.im e
    simp [ρ] at this
  norm_num [SpecialLinearGroup.coe_mul, coe_S, coe_T, Matrix.mul_fin_two] at h
  exact (mul_eq_zero.mp (show (((ρ : ℂ) + 1) ^ 4 - 1) * E₄ ρ = 0 by
    rw [sub_mul, one_mul, ← h, sub_self])).resolve_left (sub_ne_zero.mpr hne)

private def jfun : ℍ → ℂ := (E₄.pow 3 : ℍ → ℂ) / Δ
private def jnum : ℂ → ℂ := Q ^ 3 / dslope (cuspFunction 1 Δ) 0

private lemma j_invariant (γ : SL(2, ℤ)) (z : ℍ) : jfun (γ • z) = jfun z := by
  have h : jfun ∣[(12:ℤ)-12] γ = jfun := by
    rw [jfun, div_slash_SL2, sl Δ]
    exact congrArg (· / (Δ : ℍ → ℂ)) (sl (E₄.pow 3) γ)
  simpa using (slash_action_eq'_iff _ _ _ _).mp (congrFun h z)

private lemma j_holo : MDiff jfun :=
  (ModularFormClass.holo (E₄.pow 3)).div (ModularFormClass.holo Δ) discriminant_ne_zero

private lemma delta_slope : dslope (cuspFunction 1 Δ) 0 0 = 1 := by
  rw [dslope_same, CuspForm.coe_discriminant]
  simpa [qExpansion_coeff, iteratedDeriv_one] using discriminant_qExpansion_coeff_one

private lemma j_analytic : AnalyticAt ℂ jnum 0 :=
  (Qanalytic.pow 3).div (slope_analytic
    (ModularFormClass.analyticAt_cuspFunction_zero Δ one_pos one_mem_strictPeriods_SL))
    (by rw [delta_slope]; exact one_ne_zero)

private lemma j_zero : jnum 0 = 1 := by
  rw [jnum, Pi.div_apply, Pi.pow_apply, Qzero, delta_slope, one_pow, div_one]

private lemma j_eq (z : ℍ) : jfun z = jnum (q z) / q z := by
  have h := congrFun (slope_eq (CuspFormClass.cuspFunction_apply_zero Δ one_pos
    one_mem_strictPeriods_SL)) (q z)
  rw [Pi.mul_apply, id_eq, SlashInvariantFormClass.eq_cuspFunction Δ z
    one_mem_strictPeriods_SL one_ne_zero] at h
  simp only [jfun, jnum, ModularForm.coe_pow, Pi.div_apply, Pi.pow_apply, Qparam,
    div_div, mul_comm (dslope _ _ _), h]

private def dnum (m : ℕ) (b : ℂ → ℂ) : ℂ → ℂ := id * deriv b - (m : ℂ) • b

private lemma dnum_an {b : ℂ → ℂ} (hb : AnalyticAt ℂ b 0) (m : ℕ) :
    AnalyticAt ℂ (dnum m b) 0 :=
  (analyticAt_id.mul hb.deriv).sub (analyticAt_const.smul hb)

private lemma dnum_coeff {b : ℂ → ℂ} (hb : AnalyticAt ℂ b 0) (n : ℕ) :
    (jet (dnum (n+1) b)).coeff (n+1) = 0 := by
  have ha : AnalyticAt ℂ (((n+1 : ℕ) : ℂ) • b) 0 := analyticAt_const.smul hb
  rw [dnum, jet_sub (analyticAt_id.mul hb.deriv) ha, map_sub,
    jet_shift hb.deriv]
  simp only [jet, PowerSeries.coeff_mk, iteratedDeriv_const_smul_field, iteratedDeriv_succ',
    Nat.factorial_succ, Nat.cast_mul, smul_eq_mul]
  field_simp [Nat.factorial_ne_zero]
  ring

open Derivative in
private lemma normalized_eq (m : ℕ) (b : ℂ → ℂ) (f : ℍ → ℂ)
    (h : ∀ z : ℍ, f z = b (q z) / q z ^ m) (z : ℍ) (hb : DifferentiableAt ℂ b (q z)) :
    D f z = dnum m b (q z) / q z ^ m := by
  let c : ℂ := 2 * π * I
  have hc : c ≠ 0 := by simp [c, Real.pi_ne_zero]
  have hq : HasDerivAt q (q z * c) (z : ℂ) := by
    unfold Periodic.qParam
    simpa [c] using
      ((hasDerivAt_id' (z : ℂ)).const_mul c).cexp
  have hn : q z ≠ 0 := Periodic.qParam_ne_zero _
  have hh : (f ∘ ofComplex) =ᶠ[𝓝 (z : ℂ)] (b ∘ q) / q ^ m := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    simp [ofComplex_apply_of_im_pos hw, h]
  have hd := (hb.hasDerivAt.comp (z : ℂ) hq).div (hq.pow m) (pow_ne_zero _ hn)
  rw [normalizedDerivOfComplex, hh.deriv_eq, hd.deriv]
  change c⁻¹ * _ = _
  simp only [dnum, Pi.sub_apply, Pi.mul_apply, id_eq, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
    Pi.pow_apply]
  cases m with
  | zero => simp; field_simp
  | succ m =>
    simp only [Nat.add_sub_cancel, pow_succ]
    field_simp

-- Cancel the pole of an analytic numerator one order at a time by derivatives
-- of powers of j. The derivatives have weight two and zero constant term.
open Derivative in
private lemma principal (n : ℕ) (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) :
    ∃ H : ℍ → ℂ, MDiff H ∧ (∀ γ : SL(2, ℤ), H ∣[(2:ℤ)] γ = H) ∧
      Tendsto (fun z : ℍ => f (q z) / q z ^ n - H z) atImInfty (𝓝 ((jet f).coeff n)) := by
  induction n generalizing f with
  | zero =>
    refine ⟨fun _ => 0, mdifferentiable_const, fun γ => ?_, ?_⟩
    · ext1; simp [SL_slash_apply]
    · rw [jet_zero]
      simpa [comp_def] using hf.continuousAt.tendsto.comp (qParam_tendsto_atImInfty (h := 1) one_pos)
  | succ n ih =>
    let m := n+1
    let a := -f 0 / (m : ℂ)
    let b := a • jnum ^ m
    let W := a • jfun ^ m
    have hb : AnalyticAt ℂ b 0 := analyticAt_const.smul (j_analytic.pow m)
    have hw : MDiff W := (j_holo.pow m).const_smul a
    have hwsl (γ : SL(2, ℤ)) : W ∣[(0:ℤ)] γ = W := by
      ext1 z
      simp only [W, SL_slash_apply, neg_zero, zpow_zero, mul_one, Pi.smul_apply, Pi.pow_apply,
        j_invariant]
    have hdsl (γ : SL(2, ℤ)) : D W ∣[(2:ℤ)] γ = D W := by
      ext1 z
      simpa [hwsl] using congrFun (normalizedDerivOfComplex_SL_slash (k := 0) hw (γ := γ)).symm z
    have heq (z : ℍ) : W z = b (q z) / q z ^ m := by
      simp [W, b, smul_eq_mul, j_eq, div_pow, mul_div_assoc]
    let g := f - dnum m b
    have hg : AnalyticAt ℂ g 0 := hf.sub (dnum_an hb m)
    have hg0 : g 0 = 0 := by
      have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      simp only [g, Pi.sub_apply, dnum, Pi.mul_apply, id_eq, zero_mul, Pi.smul_apply,
        b, Pi.pow_apply, j_zero, one_pow, smul_eq_mul, mul_one, a]
      field_simp
      ring
    have hs := slope_analytic hg
    obtain ⟨H, hH, hsl, ht⟩ := ih (dslope g 0) hs
    refine ⟨D W + H, (normalizedDerivOfComplex_mdifferentiable hw).add hH, fun γ => ?_, ?_⟩
    · ext1 z
      simpa only [SL_slash_apply, Pi.add_apply, add_mul] using
        congrArg₂ (· + ·) (congrFun (hdsl γ) z) (congrFun (hsl γ) z)
    rw [← jet_shift hs, slope_eq hg0, show jet g = _ from jet_sub hf (dnum_an hb m),
      map_sub, dnum_coeff hb n, sub_zero] at ht
    apply ht.congr'
    filter_upwards [(qParam_tendsto_atImInfty (h := 1) one_pos).eventually
      hb.eventually_analyticAt] with z hz
    have hgz := congrFun (slope_eq hg0) (q z)
    simp only [Pi.mul_apply, id_eq, g, Pi.sub_apply] at hgz
    rw [Pi.add_apply, normalized_eq m b W heq z hz.differentiableAt, ← sub_sub,
      ← sub_div, ← hgz, pow_succ', mul_div_mul_left _ _ (Periodic.qParam_ne_zero _)]

-- Weight-six Poincaré series indexed by primitive bottom rows (both signs).
private abbrev Row := gammaSet 1 1 0

private lemma row_exists (v : Row) : ∃ A : SL(2, ℤ), A 1 = v.val := by
  obtain ⟨A, _, hA⟩ := bottom_row_surj ((mem_gammaSet_one _).mp v.property)
  exact ⟨A, hA⟩

private def liftRow (v : Row) := (row_exists v).choose

private lemma row_eq (v : Row) : liftRow v 1 = v.val := (row_exists v).choose_spec

private def move (γ : SL(2, ℤ)) : Row ≃ Row :=
  (gammaSetEquiv (N := 1) (r := 1) 0 γ).trans (gammaSet_one_equiv 1 _ 0)

private def seed (n : ℕ) (z : ℍ) := (q z ^ n)⁻¹

private lemma seed_holo (n : ℕ) : MDiff (seed n) := by
  have hd : Differentiable ℂ (fun z : ℂ => (q z ^ n)⁻¹) := by
    apply Differentiable.inv
    · unfold Periodic.qParam
      fun_prop
    · exact fun z => pow_ne_zero _ (Periodic.qParam_ne_zero _)
  exact hd.comp_mdifferentiable UpperHalfPlane.mdifferentiable_coe

private lemma seed_T (n : ℕ) (k : ℤ) (z : ℍ) : seed n (T ^ k • z) = seed n z := by
  simp only [seed, coe_T_zpow_smul_eq, Periodic.qParam, Complex.ofReal_one, div_one, mul_add,
    Complex.exp_add, mul_comm _ (k : ℂ), exp_int_mul_two_pi_mul_I, mul_one]

private lemma same_seed (n : ℕ) {A B : SL(2, ℤ)} (h : A 1 = B 1) (z : ℍ) :
    seed n (A • z) = seed n (B • z) := by
  have hc : (A * B⁻¹) 1 0 = 0 := by
    change (A.val * B.val.adjugate) 1 0 = 0
    rw [Matrix.mul_apply, Fin.sum_univ_two, adjugate_fin_two, h]
    simp [mul_comm]
  obtain ⟨k, hk⟩ := exists_eq_T_zpow_of_c_eq_zero hc
  simpa only [mul_smul, inv_smul_smul, seed_T] using congrArg (seed n) (hk (B • z))

private def term (n : ℕ) (v : Row) (z : ℍ) :=
  seed n (liftRow v • z) * eisSummand 6 v.val z

private lemma term_slash (n : ℕ) (v : Row) {A : SL(2, ℤ)} (hA : A 1 = v.val) :
    term n v = seed n ∣[(6:ℤ)] A := by
  ext1 z
  rw [SL_slash_apply, denom_apply, term, same_seed n ((row_eq v).trans hA.symm), eisSummand, hA]

private lemma term_move (n : ℕ) (γ : SL(2, ℤ)) (v : Row) :
    term n ((move γ) v) = term n v ∣[(6:ℤ)] γ := by
  have h : (liftRow v * γ) 1 = (move γ v).val := by
    change (liftRow v * γ) 1 = v.val ᵥ* γ.val
    rw [← row_eq v]
    rfl
  rw [term_slash n _ h, term_slash n _ (row_eq v), SlashAction.slash_mul]

private def poin (n : ℕ) (z : ℍ) := ∑' v : Row, term n v z

private lemma poin_sl (n : ℕ) (γ : SL(2, ℤ)) : poin n ∣[(6:ℤ)] γ = poin n := by
  ext1 z
  rw [SL_slash_apply, poin, poin, ← tsum_mul_right, ← (move γ).tsum_eq (fun v => term n v z)]
  exact tsum_congr fun v => by rw [term_move, SL_slash_apply]

private def rest (n : ℕ) (v : Row) : ℍ → ℂ := if v.val 0 = 0 then 0 else term n v

private lemma denom_lower (v : Row) (hv : v.val 0 ≠ 0) (z : ℍ) :
    z.im ≤ ‖(v.val 0 : ℂ) * z + v.val 1‖ := by
  apply le_trans _ (Complex.abs_im_le_norm _)
  simp only [add_im, mul_im, intCast_re, intCast_im, zero_mul, add_zero, abs_mul, coe_im,
    abs_of_pos z.im_pos]
  exact le_mul_of_one_le_left z.im_pos.le (by exact_mod_cast Int.one_le_abs hv)

private def major (n : ℕ) (A B : ℝ) (hB : 0 < B) (v : Row) : ℝ :=
  Real.exp (2 * π * n / B) *
    (r ⟨⟨A,B⟩, hB⟩ ^ (-(4:ℝ)) * ‖v.val‖ ^ (-(4:ℝ)))

private lemma major_sum (n : ℕ) (A B : ℝ) (hB : 0 < B) : Summable (major n A B hB) :=
  (((summable_one_div_norm_rpow (show (2:ℝ) < 4 by norm_num)).subtype
    (· ∈ gammaSet 1 1 0)).mul_left _).mul_left _

private lemma major_pos (n : ℕ) (A B : ℝ) (hB : 0 < B) (v : Row) : 0 ≤ major n A B hB v := by
  have := r_pos (⟨⟨A,B⟩, hB⟩ : ℍ)
  unfold major
  positivity

private lemma seed_norm (n : ℕ) (z : ℍ) :
    ‖seed n z‖ = Real.exp (2 * π * n * z.im) := by
  rw [seed, norm_inv, norm_pow, Periodic.norm_qParam, ← Real.exp_nat_mul, ← Real.exp_neg]
  simp only [coe_im]
  congr 1
  ring

private lemma rest_bound (n : ℕ) {A B : ℝ} (hB : 0 < B) (v : Row)
    {z : ℍ} (hz : z ∈ verticalStrip A B) :
    ‖rest n v z‖ ≤ major n A B hB v / z.im ^ 2 := by
  unfold rest
  split_ifs with hv
  · simp only [Pi.zero_apply, norm_zero]
    exact div_nonneg (major_pos ..) (sq_nonneg _)
  let t := ‖(v.val 0 : ℂ) * z + v.val 1‖
  have hl : z.im ≤ t := denom_lower v hv z
  have ht := z.im_pos.trans_le hl
  have hi : (liftRow v • z).im ≤ 1 / B := by
    rw [ModularGroup.im_smul_eq_div_normSq, denom_apply, row_eq, normSq_eq_norm_sq]
    change z.im / t ^ 2 ≤ 1 / B
    rw [div_le_div_iff₀ (by positivity) hB, one_mul, sq]
    exact mul_le_mul hl (hz.2.trans hl) hB.le ht.le
  have hb := summand_bound_of_mem_verticalStrip (by norm_num : (0:ℝ) ≤ 4) v.val hB hz
  rw [term, norm_mul, seed_norm, eisSummand, norm_zpow, _root_.zpow_neg, zpow_ofNat]
  change Real.exp _ * (t ^ 6)⁻¹ ≤ _
  have hs : Real.exp (2 * π * n * (liftRow v • z).im) ≤ Real.exp (2 * π * n / B) := by
    rw [Real.exp_le_exp, div_eq_mul_one_div (2 * π * n)]
    exact mul_le_mul_of_nonneg_left hi (by positivity)
  calc
    _ ≤ Real.exp (2 * π * n / B) * (t ^ 6)⁻¹ := by gcongr
    _ = Real.exp (2 * π * n / B) * (t ^ (-(4:ℝ))) / t ^ 2 := by
      rw [Real.rpow_neg ht.le, Real.rpow_ofNat]
      field_simp
    _ ≤ major n A B hB v / t ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le) (sq_nonneg _)
    _ ≤ _ := div_le_div_of_nonneg_left (major_pos ..) (by have := z.im_pos; positivity)
      (pow_le_pow_left₀ z.im_pos.le hl _)

private lemma rest_sum (n : ℕ) (z : ℍ) : Summable (fun v => rest n v z) :=
  Summable.of_norm_bounded ((major_sum n |z.re| z.im z.im_pos).div_const (z.im ^ 2))
    fun v => rest_bound n z.im_pos v (A := |z.re|) ⟨le_rfl, le_rfl⟩

private lemma rest_holo (n : ℕ) : MDiff (fun z => ∑' v, rest n v z) := by
  have hs : SummableLocallyUniformlyOn (fun v => rest n v ∘ ofComplex) upperHalfPlaneSet := by
    apply SummableLocallyUniformlyOn_of_locally_bounded isOpen_upperHalfPlaneSet
    intro K hK hKc
    have hc : ContinuousOn ofComplex upperHalfPlaneSet := by
      rw [← range_coe]
      simpa [ofComplex, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target] using
        ofComplex.continuousOn
    obtain ⟨A, B, hB, hstrip⟩ := subset_verticalStrip_of_isCompact (hKc.image_of_continuousOn (hc.mono hK))
    refine ⟨_, (major_sum n A B hB).div_const (B ^ 2), fun v w hw => ?_⟩
    have hz := hstrip (Set.mem_image_of_mem ofComplex hw)
    exact (rest_bound n hB v hz).trans (div_le_div_of_nonneg_left (major_pos ..)
      (by positivity) (pow_le_pow_left₀ hB.le hz.2 _))
  rw [UpperHalfPlane.mdifferentiable_iff]
  apply hs.differentiableOn isOpen_upperHalfPlaneSet
  intro v w hw
  have hd : MDiff (rest n v) := by
    unfold rest
    split
    · exact mdifferentiable_const
    · rw [term_slash n _ (row_eq v), SL_slash]
      exact (seed_holo n).slash _ _
  exact UpperHalfPlane.mdifferentiableAt_iff.mp (hd ⟨w, hw⟩)

private lemma term_sum (n : ℕ) (z : ℍ) :
    HasSum (fun v => term n v z) ((∑' v, rest n v z) + (seed n z + seed n z)) := by
  classical
  let u : Row := ⟨![0,1], by simp [gammaSet_one_mem_iff]⟩
  let w : Row := ⟨![0,-1], by simp [gammaSet_one_mem_iff]⟩
  refine ((rest_sum n z).hasSum.add ((hasSum_ite_eq u (seed n z)).add
    (hasSum_ite_eq w (seed n z)))).congr_fun fun v => ?_
  by_cases hv : v.val 0 = 0
  · have hd : v.val 1 = 1 ∨ v.val 1 = -1 := by
      simpa [hv, isCoprime_zero_left, Int.isUnit_iff] using (mem_gammaSet_one _).mp v.property
    have h : v = u ∨ v = w := by
      rcases hd with h | h
      · left; apply Subtype.ext; funext i; fin_cases i <;> simp [u, hv, h]
      · right; apply Subtype.ext; funext i; fin_cases i <;> simp [w, hv, h]
    obtain ⟨k, hk⟩ := exists_eq_T_zpow_of_c_eq_zero (g := liftRow v) (by rw [row_eq, hv])
    have huw : u ≠ w := fun e => by
      have := congrArg (fun x : Row => x.val 1) e
      norm_num [u,w] at this
    rw [term, hk, seed_T, rest, if_pos hv]
    rcases h with rfl | rfl
    · simp [huw, eisSummand, u]
    · norm_num [Ne.symm huw, eisSummand, w]
  · have hu : v ≠ u := by rintro rfl; exact hv rfl
    have hw : v ≠ w := by rintro rfl; exact hv rfl
    simp [rest, hv, hu, hw]

private lemma poin_holo (n : ℕ) : MDiff (poin n) := by
  rw [show poin n = (fun z => ∑' v, rest n v z) + (seed n + seed n) from
    funext fun z => (term_sum n z).tsum_eq]
  exact (rest_holo n).add ((seed_holo n).add (seed_holo n))

private lemma poin_limit (n : ℕ) :
    Tendsto (fun z => poin n z - (seed n z + seed n z)) atImInfty (𝓝 0) := by
  have him : Tendsto UpperHalfPlane.im atImInfty atTop := tendsto_comap
  refine squeeze_zero_norm' (a := fun z => (∑' v, major n 1 1 one_pos v) / z.im ^ 2) ?_
    (tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
      (f := UpperHalfPlane.im) him))
  filter_upwards [him.eventually (eventually_ge_atTop 1)] with z hz
  obtain ⟨k, hk⟩ := ModularGroup_T_zpow_mem_verticalStrip z (N := 1) one_pos
  simp only [Nat.cast_one, one_mul] at hk
  let w := T ^ k • z
  have hi : w.im = z.im := im_T_zpow_smul z k
  have hw : w ∈ verticalStrip 1 1 := verticalStrip_anti_right _ hz hk
  have hp : poin n w = poin n z := by
    have e := (slash_action_eq'_iff _ _ _ _).mp (congrFun (poin_sl n (T ^ k)) z)
    simpa only [coe_T_zpow, of_apply, cons_val_one, cons_val_zero, Int.cast_zero,
      zero_mul, zero_add, Int.cast_one, _root_.one_zpow, one_mul, w] using e
  have ht : poin n w = _ := (term_sum n w).tsum_eq
  rw [← hp, ← seed_T n k z, ht, add_sub_cancel_right, ← hi, ← tsum_div_const]
  exact (norm_tsum_le_tsum_norm (rest_sum n w).norm).trans
    ((rest_sum n w).norm.tsum_le_tsum (fun v => rest_bound n one_pos v hw)
      ((major_sum n 1 1 one_pos).div_const _))

private lemma vanish_six (F : ℍ → ℂ) (hd : MDiff F)
    (hs : ∀ γ : SL(2, ℤ), F ∣[(6:ℤ)] γ = F)
    (ht : Tendsto F atImInfty (𝓝 0)) : F = 0 := by
  let f : CuspForm 𝒮ℒ 6 :=
    { toFun := F
      holo' := hd
      slash_action_eq' := fun _ ⟨γ, hγ⟩ => hγ ▸ hs γ
      zero_at_cusps' := fun {c} hc => (OnePoint.isZeroAt_iff_forall_SL2Z hc).mpr fun γ _ => by
        rw [hs]; exact ht }
  have h : f = 0 := rank_zero_iff_forall_zero.mp
    (CuspForm.rank_eq_zero_of_weight_lt_twelve (by decide : (6:ℤ) < 12)) f
  exact congrArg DFunLike.coe h

private lemma poin_rho (n : ℕ) :
    poin n ρ = 2 * (ch11QuotCoeff 1 (ch11QTrunc n) n : ℂ) * E₆ ρ := by
  let a : ℂ := ch11QuotCoeff 1 (ch11QTrunc n) n
  obtain ⟨H, hd, hs, ht⟩ := principal n _ (Qanalytic.inv (by rw [Qzero]; exact one_ne_zero))
  rw [inv_coeff] at ht
  let U := (E₄ : ℍ → ℂ) * H
  have hu : Tendsto (fun z => seed n z - U z) atImInfty (𝓝 a) := by
    have hq : Tendsto (E₄ : ℍ → ℂ) atImInfty (𝓝 1) := by
      simpa only [comp_def, Qparam, Qzero] using
        Qanalytic.continuousAt.tendsto.comp (qParam_tendsto_atImInfty one_pos)
    rw [← one_mul a]
    apply (hq.mul ht).congr'
    filter_upwards [hq.eventually_ne one_ne_zero] with z hz
    rw [Pi.inv_apply, Qparam, mul_sub, ← mul_div_assoc, mul_inv_cancel₀ hz, one_div]
    rfl
  have hsl (γ : SL(2, ℤ)) : U ∣[(6:ℤ)] γ = U := by
    change U ∣[(4:ℤ)+2] γ = U
    rw [show U = _ from rfl, mul_slash_SL2, sl E₄, hs]
  have hul : MDiff U := (ModularFormClass.holo E₄).mul hd
  have he6 : Tendsto (E₆ : ℍ → ℂ) atImInfty (𝓝 1) := by
    have h0 : cuspFunction 1 E₆ 0 = 1 :=
      (jet_zero _).symm.trans (E_qExpansion_coeff_zero _ ⟨3, rfl⟩)
    simpa only [comp_def, SlashInvariantFormClass.eq_cuspFunction E₆ _ one_mem_strictPeriods_SL
      one_ne_zero, h0] using (ModularFormClass.analyticAt_cuspFunction_zero E₆ one_pos
        one_mem_strictPeriods_SL).continuousAt.tendsto.comp (qParam_tendsto_atImInfty one_pos)
  let F := poin n - (U + U) - (2*a) • (E₆ : ℍ → ℂ)
  have hf : F = 0 := by
    apply vanish_six _ (((poin_holo n).sub (hul.add hul)).sub
      ((ModularFormClass.holo E₆).const_smul (2*a)))
    · intro γ
      simp only [sub_eq_add_neg, SlashAction.add_slash, SlashAction.neg_slash, SL_smul_slash,
        poin_sl, hsl, sl E₆]
    · have hh := ((poin_limit n).add (hu.add hu)).sub (he6.const_mul (2*a))
      rw [show (0:ℂ) + (a+a) - 2*a*1 = 0 by ring] at hh
      apply hh.congr'
      exact Eventually.of_forall fun z => by
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
  have hh := congrFun hf ρ
  simpa only [F, U, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, Qrho, zero_mul,
    zero_add, sub_zero, Pi.zero_apply, sub_eq_zero, smul_eq_mul] using hh

-- Lambert series at the elliptic point.
private def R : ℝ := Real.exp (π * Real.sqrt 3)

private lemma Rbig : 100 < R := by
  have h : 5 < π * Real.sqrt 3 := by
    have ht : 5/3 < Real.sqrt 3 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    nlinarith [Real.pi_gt_three]
  have hh := Real.exp_lt_exp.mpr h
  change 100 < Real.exp _
  refine lt_trans ?_ hh
  rw [show (5:ℝ) = (5:ℕ) * (1:ℝ) by norm_num, Real.exp_nat_mul]
  exact lt_trans (by norm_num : (100:ℝ) < (2.7:ℝ)^5)
    (pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) (by decide))

private lemma rho_param : q ρ = ((-1 / R : ℝ) : ℂ) := by
  have he : 2 * (π:ℂ) * I * (ρ:ℂ) = -(π * I) + -((π * Real.sqrt 3 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [ρ] <;> ring
  rw [Periodic.qParam, ofReal_one, div_one, he, Complex.exp_add, exp_neg_pi_mul_I,
    Complex.exp_neg, ← Complex.ofReal_exp]
  simp [R, div_eq_mul_inv]

private def gseq (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ (k + 1) * ((k + 1 : ℕ) : ℝ) ^ 5 /
    (Real.exp ((k + 1) * π * Real.sqrt 3) - (-1 : ℝ) ^ (k + 1))

private lemma gseq_eq (k : ℕ) :
    gseq k = (-1 : ℝ) ^ (k+1) * (k+1 : ℝ) ^ 5 / (R ^ (k+1) - (-1 : ℝ) ^ (k+1)) := by
  rw [gseq, R, ← Real.exp_nat_mul]
  simp [mul_assoc]

private lemma gseq_lambert (k : ℕ) :
    gseq k = ((k+1 : ℕ) : ℝ) ^ 5 * (-1 / R) ^ (k+1) / (1 - (-1 / R) ^ (k+1)) := by
  have hr : R ≠ 0 := (Real.exp_pos _).ne'
  rw [gseq_eq, div_pow, one_sub_div (pow_ne_zero (k+1) hr)]
  push_cast
  rw [← mul_div_assoc, div_div_div_cancel_right₀ (pow_ne_zero _ hr), mul_comm]

private lemma gseq_sum : Summable gseq := by
  have hr : ‖(-1 / R : ℝ)‖ < 1 := by
    have := Rbig
    rw [Real.norm_eq_abs, abs_div, abs_neg, abs_one, abs_of_pos (by linarith : 0 < R)]
    rw [div_lt_iff₀ (by linarith : 0 < R)]
    linarith
  have hs := summable_norm_pow_mul_geometric_div_one_sub 5 hr
  rw [← summable_nat_add_iff 1] at hs
  exact hs.congr fun k => (gseq_lambert k).symm

private lemma gseq_pair (k : ℕ) : gseq (2*k) + gseq (2*k+1) ≤ 0 := by
  have hr : 100 < R := Rbig
  have hr1 : 1 ≤ R := by linarith
  have hh : (-1:ℝ) ^ (2*k+1) = -1 := by rw [pow_succ, pow_mul]; norm_num
  rw [gseq_eq, gseq_eq, pow_succ (-1:ℝ) (2*k+1), hh, pow_succ R (2*k+1)]
  let x : ℝ := ↑(2*k : ℕ) + 1
  let y := R ^ (2*k+1)
  have hy : 1 ≤ y := one_le_pow₀ hr1
  rw [Nat.cast_add, Nat.cast_one, neg_mul_neg, one_mul, one_mul, neg_one_mul, neg_div, sub_neg_eq_add]
  change -(x ^ 5 / (y + 1)) + (x+1) ^ 5 / (y * R - 1) ≤ 0
  have hx : 1 ≤ x := by unfold x; simp
  have hd : 32 * (y+1) ≤ y * R - 1 := by nlinarith
  rw [neg_add_nonpos_iff, div_le_div_iff₀ (by linarith) (by linarith)]
  calc
    _ ≤ (2*x)^5 * (y+1) := by gcongr; linarith
    _ = x^5 * (32 * (y+1)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity)

private lemma valid : ch11GValid := by
  refine ⟨gseq_sum, ?_⟩
  change 0 < 1 - 504 * ∑' k, gseq k
  have he : Summable (fun k => gseq (2*k)) :=
    gseq_sum.comp_injective (i := fun k => 2*k) (by intro a b h; dsimp at h; omega)
  have ho : Summable (fun k => gseq (2*k+1)) :=
    gseq_sum.comp_injective (i := fun k => 2*k+1) (by intro a b h; dsimp at h; omega)
  rw [← tsum_even_add_odd he ho, ← he.tsum_add ho]
  linarith [tsum_nonpos (L := SummationFilter.unconditional ℕ) gseq_pair]

private lemma G_rho : E₆ ρ = (ch11G : ℂ) := by
  have hq : ‖q ρ‖ < 1 := Periodic.norm_qParam_lt_one one_pos ρ.im_pos
  have he := q_expansion_bernoulli (by decide : 3 ≤ 6) ⟨3, rfl⟩ ρ
  simp only [zpow_natCast, show cexp (2 * π * I * ρ) = q ρ by simp [Periodic.qParam],
    ← tsum_pow_div_one_sub_eq_tsum_sigma hq] at he
  change E₆ ρ = ((1 - 504 * ∑' k, gseq k : ℝ) : ℂ)
  rw [he, tsum_pnat_eq_tsum_succ (f := fun m : ℕ => (m:ℂ) ^ (6-1:ℕ) * q ρ ^ m / (1 - q ρ ^ m)),
    ofReal_sub, ofReal_one, ofReal_mul, ofReal_tsum]
  norm_num only [show bernoulli 6 = 1 / 42 by decide +kernel, Nat.cast_ofNat, Rat.cast_div,
    Rat.cast_one, Rat.cast_ofNat, ofReal_ofNat]
  congr 2
  norm_num
  exact tsum_congr fun k => by rw [gseq_lambert, rho_param]; push_cast; rfl

-- The real part of the summand is invariant under the dihedral group.
private def valAt (n : ℕ) (u w : ℂ) := (q (u / w) ^ n)⁻¹ * (w ^ 6)⁻¹

private lemma term_matrix (n : ℕ) (v : Row) (a b c d : ℤ)
    (hc : v.val 0 = c) (hd : v.val 1 = d) (h : a*d - b*c = 1) :
    term n v ρ = valAt n (a * (ρ:ℂ) + b) (c * (ρ:ℂ) + d) := by
  let A : SL(2, ℤ) := ⟨!![a,b;c,d], by simpa [det_fin_two] using h⟩
  have ha : A 1 = v.val := by
    funext i; fin_cases i <;> simp [A, hc, hd]
  rw [term_slash n _ ha, SL_slash_apply, denom_apply, seed, _root_.zpow_neg, zpow_ofNat]
  have he : ((A • ρ : ℍ) : ℂ) = (a * (ρ:ℂ) + b) / (c * (ρ:ℂ) + d) := by
    rw [specialLinearGroup_apply]
    simp [A]
  rw [he]
  rfl

private def mass (n : ℕ) (v : Row) := (term n v ρ).re

private lemma mass_sum (n : ℕ) :
    HasSum (mass n) (2 * (ch11QuotCoeff 1 (ch11QTrunc n) n : ℝ) * ch11G) := by
  have h : HasSum (fun v => term n v ρ) (poin n ρ) := (term_sum n ρ).summable.hasSum
  rw [poin_rho, G_rho] at h
  unfold mass
  simpa using Complex.hasSum_re h

private def rot := move (S*T)
private lemma rot0 (v : Row) : (rot v).val 0 = v.val 1 := by
  change (v.val ᵥ* (S.val*T.val)) 0 = _
  rw [vecMul, dotProduct, Fin.sum_univ_two]
  simp [coe_S, coe_T, Matrix.mul_apply, Fin.sum_univ_two]
private lemma rot1 (v : Row) : (rot v).val 1 = v.val 1 - v.val 0 := by
  change (v.val ᵥ* (S.val*T.val)) 1 = _
  rw [vecMul, dotProduct, Fin.sum_univ_two]
  simp [coe_S, coe_T, Matrix.mul_apply, Fin.sum_univ_two, sub_eq_add_neg, add_comm]

private lemma mass_rot (n : ℕ) (v : Row) : mass n (rot v) = mass n v := by
  have h : ((ρ:ℂ)+1)^6 = 1 := by
    have h3 : ((ρ:ℂ)+1)^3 = -1 := by linear_combination ((ρ:ℂ)+2) * ρ_sq
    rw [show 6 = 3*2 by rfl, pow_mul, h3]; norm_num
  unfold mass rot
  rw [term_move, SL_slash_apply, stabilizer_ρ.mpr (by simp), denom_apply, _root_.zpow_neg,
    zpow_ofNat]
  norm_num [SpecialLinearGroup.coe_mul, coe_S, coe_T, Matrix.mul_fin_two, h]

private def reflRow (v : Row) : Row :=
  ⟨![v.val 0, v.val 0 - v.val 1], (mem_gammaSet_one _).mpr (by
    simpa [sub_eq_add_neg, add_comm] using
      ((mem_gammaSet_one _).mp v.property).neg_right.add_mul_right_right 1)⟩

private def mirror : Row ≃ Row := Involutive.toPerm reflRow (by
  intro v
  apply Subtype.ext; funext i; fin_cases i <;> simp [reflRow])

open scoped ComplexConjugate in
private lemma valAt_mirror (n : ℕ) (u w : ℂ) :
    valAt n (conj u) (-conj w) = conj (valAt n u w) := by
  have hq : q (conj u / -conj w) = conj (q (u / w)) := by
    simp [Periodic.qParam, ← Complex.exp_conj, div_neg, map_ofNat]
  rw [valAt, valAt, hq, Even.neg_pow (by decide : Even 6)]
  simp

open scoped ComplexConjugate in
private lemma mass_mirror (n : ℕ) (v : Row) : mass n (mirror v) = mass n v := by
  let A := liftRow v
  let a := A 0 0
  let b := A 0 1
  let c := v.val 0
  let d := v.val 1
  have h : a*d - b*c = 1 := by
    have he := A.det_coe
    rw [det_fin_two, show A 1 = _ from row_eq v] at he
    exact he
  have hρ : conj (ρ:ℂ) = -ρ - 1 := by
    apply Complex.ext <;> simp [ρ]
    ring
  have hu : ((-a:ℤ):ℂ)*ρ + ((b-a:ℤ):ℂ) = conj (a*(ρ:ℂ)+b) := by
    simp [hρ]; ring
  have hw : (c:ℂ)*ρ + ((c-d:ℤ):ℂ) = -conj (c*(ρ:ℂ)+d) := by
    simp [hρ]; ring
  unfold mass
  rw [term_matrix n (mirror v) (-a) (b-a) c (c-d) rfl rfl (by linear_combination h),
    term_matrix n v a b c d rfl rfl h, hu, hw, valAt_mirror, conj_re]

private def sector (n : ℕ) (v : Row) : ℝ :=
  if 0 ≤ v.val 1 ∧ v.val 1 < v.val 0 then mass n v else 0

private def innerMass (n : ℕ) (v : Row) : ℝ :=
  if 0 < v.val 1 ∧ 2*v.val 1 < v.val 0 then mass n v else 0

private lemma sector_sum (n : ℕ) :
    6 * (∑' v, sector n v) = 2 * (ch11QuotCoeff 1 (ch11QTrunc n) n : ℝ) * ch11G := by
  have h : Summable (sector n) := by
    exact ((mass_sum n).summable.indicator {v | 0 ≤ v.val 1 ∧ v.val 1 < v.val 0}).congr
      fun v => by simp [Set.indicator, sector]
  have h0 := h.hasSum
  have h1 := rot.hasSum_iff.mpr h0
  have h2 := rot.hasSum_iff.mpr h1
  have h3 := rot.hasSum_iff.mpr h2
  have h4 := rot.hasSum_iff.mpr h3
  have h5 := rot.hasSum_iff.mpr h4
  let s := ∑' v, sector n v
  have he : HasSum (mass n) (s+s+s+s+s+s) := by
    refine (((((h0.add h1).add h2).add h3).add h4).add h5).congr_fun fun v => ?_
    have hn : v.val 0 ≠ 0 ∨ v.val 1 ≠ 0 := by
      by_contra! he
      have hg := (gammaSet_one_mem_iff 1 _).mp v.property
      simp [he.1, he.2] at hg
    simp only [Function.comp_apply, sector, rot0, rot1, mass_rot]
    split_ifs <;> first | omega | simp
  rw [← he.unique (mass_sum n)]
  unfold s
  ring

private def vOne : Row := ⟨![1,0], by simp [gammaSet_one_mem_iff]⟩
private def vThree : Row := ⟨![2,1], by simp [gammaSet_one_mem_iff]⟩

private lemma innerMass_sum (n : ℕ) : Summable (innerMass n) :=
  ((mass_sum n).summable.indicator {v | 0 < v.val 1 ∧ 2*v.val 1 < v.val 0}).congr
    fun v => by simp [Set.indicator, innerMass]

private lemma sector_split (n : ℕ) :
    ∑' v, sector n v = mass n vOne + mass n vThree + 2 * ∑' v, innerMass n v := by
  classical
  rw [two_mul]
  have h := (innerMass_sum n).hasSum
  refine (((hasSum_ite_eq vOne (mass n vOne)).add (hasSum_ite_eq vThree (mass n vThree))).add
    (h.add (mirror.hasSum_iff.mpr h))).congr_fun (g := sector n) ?_ |>.tsum_eq
  intro v
  have hv : vOne ≠ vThree := fun e => by
    have := congrArg (fun x : Row => x.val 1) e
    norm_num [vOne, vThree] at this
  simp only [Function.comp_apply, sector, innerMass, mass_mirror, show (mirror v).val 0 = v.val 0
    from rfl, show (mirror v).val 1 = v.val 0 - v.val 1 from rfl]
  by_cases h1 : v = vOne
  · subst v
    rw [if_pos rfl, if_neg hv]
    norm_num [vOne]
  by_cases h3 : v = vThree
  · subst v
    rw [if_neg h1, if_pos rfl]
    norm_num [vThree]
  have hc := (mem_gammaSet_one _).mp v.property
  have h0 : v.val 1 = 0 → v.val 0 ≤ 0 := by
    intro hd
    have hu := Int.isUnit_iff.mp (hc.isUnit_of_dvd (by rw [hd]; simp))
    by_contra! hlt
    apply h1
    apply Subtype.ext; funext i; fin_cases i <;> simp [vOne] <;> omega
  have h2 : v.val 0 = 2*v.val 1 → v.val 1 ≤ 0 := by
    intro hd
    have hu := Int.isUnit_iff.mp (hc.symm.isUnit_of_dvd (by rw [hd]; simp))
    by_contra! hlt
    apply h3
    apply Subtype.ext; funext i; fin_cases i <;> simp [vThree] <;> omega
  rw [if_neg h1, if_neg h3]
  split_ifs <;> first | omega | simp

-- The open chamber is reindexed by the finite sets in the statement.
private lemma mem_reps (l c d : ℕ) :
    (c,d) ∈ ch11EReps l ↔ 0 < d ∧ 2*d < c ∧ c^2 + d^2 = l + c*d ∧ Nat.Coprime c d := by
  simp only [ch11EReps, Finset.mem_filter]
  exact and_iff_right_of_imp fun ⟨_, h, he, _⟩ => by
    have hc : c ≤ l := by nlinarith [Nat.mul_le_mul_left c (show d+1 ≤ c by omega)]
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩

private lemma rep_large {l c d : ℕ} (h : (c,d) ∈ ch11EReps l) : 3 < l := by
  obtain ⟨hd,hc,he,_⟩ := (mem_reps ..).mp h
  nlinarith [Nat.mul_le_mul_left c (show d+2 ≤ c by omega)]

private abbrev Reps := (l : ℕ) × ↥(ch11EReps l)

private def rowOf (x : Reps) : Row :=
  ⟨![(x.2.val.1 : ℤ), (x.2.val.2 : ℤ)], (mem_gammaSet_one _).mpr
    (((mem_reps ..).mp x.2.property).2.2.2.isCoprime)⟩

private lemma rowOf_inj : Injective rowOf := by
  rintro ⟨l,⟨⟨c,d⟩,h⟩⟩ ⟨m,⟨⟨a,b⟩,g⟩⟩ he
  have hc : c = a := Int.ofNat_inj.mp (congrArg (fun v : Row => v.val 0) he)
  have hd : d = b := Int.ofNat_inj.mp (congrArg (fun v : Row => v.val 1) he)
  subst a b
  have hl := ((mem_reps ..).mp h).2.2.1
  have hm := ((mem_reps ..).mp g).2.2.1
  obtain rfl : l = m := by omega
  rfl

private lemma rowOf_range (v : Row) (h : 0 < v.val 1 ∧ 2*v.val 1 < v.val 0) :
    v ∈ Set.range rowOf := by
  let c := (v.val 0).natAbs
  let d := (v.val 1).natAbs
  have ec : (c : ℤ) = v.val 0 := Int.natAbs_of_nonneg (by omega)
  have ed : (d : ℤ) = v.val 1 := Int.natAbs_of_nonneg (by omega)
  have hc : 2*d < c := by omega
  have he : (c,d) ∈ ch11EReps (c^2 + d^2 - c*d) := by
    refine (mem_reps ..).mpr ⟨by omega, hc, ?_,
      Int.isCoprime_iff_nat_coprime.mp ((mem_gammaSet_one _).mp v.property)⟩
    exact (Nat.sub_add_cancel (by nlinarith [Nat.mul_le_mul_left c (show d ≤ c by omega)])).symm
  refine ⟨⟨_, ⟨(c,d),he⟩⟩, Subtype.ext ?_⟩
  funext i
  fin_cases i
  · exact ec
  · exact ed

private lemma rowOf_sum (n : ℕ) :
    HasSum (fun x : Reps => mass n (rowOf x)) (∑' v, innerMass n v) := by
  have h : ∀ v ∉ Set.range rowOf, innerMass n v = 0 :=
    fun v hv => if_neg (fun e => hv (rowOf_range v e))
  refine ((rowOf_inj.hasSum_iff h).mpr (innerMass_sum n).hasSum).congr_fun fun x => ?_
  have hx := (mem_reps ..).mp x.2.property
  change mass n (rowOf x) = if 0 < (x.2.val.2 : ℤ) ∧ 2*(x.2.val.2 : ℤ) < x.2.val.1
    then mass n (rowOf x) else 0
  exact (if_pos (by exact_mod_cast And.intro hx.1 hx.2.1)).symm

private lemma bezout_det {c d : ℕ} (hc : 1 < c) (h : Nat.Coprime c d) :
    (ch11Bezout c d).1 * d - (ch11Bezout c d).2 * c = (1:ℤ) := by
  obtain ⟨a, ha, he⟩ := Nat.exists_mul_mod_eq_one_of_coprime h.symm hc
  rw [mul_comm] at he
  have hi : ch11Inverse c d = a := by
    rw [ch11Inverse, Finset.sum_eq_single_of_mem a (Finset.mem_range.mpr ha), if_pos he]
    intro b hb hne
    refine if_neg fun e => hne ?_
    have hm : b*d ≡ a*d [MOD c] := e.trans he.symm
    exact (Nat.ModEq.cancel_right_of_coprime h hm).eq_of_lt_of_lt (Finset.mem_range.mp hb) ha
  have hm : 1 ≡ a*d [MOD c] := (Nat.mod_eq_of_lt hc).trans he.symm
  have hv := Nat.modEq_iff_dvd.mp hm
  push_cast at hv
  simp only [ch11Bezout, hi, Int.ediv_mul_cancel hv]
  ring

-- Polar form of a single residue. A signed real scale also covers the
-- two boundary rays, where the sixth power is already real.
private lemma valAt_re (n : ℕ) (u w : ℂ) (s θ : ℝ)
    (hw : w^6 = (s:ℂ) * cexp (6 * θ * I)) :
    (valAt n u w).re =
      Real.cos (-2 * π * n * (u/w).re - 6*θ) / s *
      Real.exp (2 * π * n * (u/w).im) := by
  let z := u/w
  have he : valAt n u w =
      cexp (-((n:ℂ) * (2 * π * I * z)) - 6 * θ * I) / s := by
    rw [valAt, hw, Periodic.qParam, ofReal_one, div_one, ← Complex.exp_nat_mul,
      Complex.exp_sub, Complex.exp_neg]
    simp only [z, div_eq_mul_inv, mul_inv]
    ring
  rw [he, Complex.div_ofReal_re, Complex.exp_re]
  have hr : (-((n:ℂ) * (2 * π * I * z)) - 6 * θ * I).re = 2 * π * n * z.im := by
    simp; ring
  have hi : (-((n:ℂ) * (2 * π * I * z)) - 6 * θ * I).im = -2 * π * n * z.re - 6*θ := by
    simp; ring
  rw [hr, hi]
  unfold z
  ring

private lemma rho_norm (c d : ℝ) :
    Complex.normSq ((c:ℂ)*ρ + d) = c^2 + d^2 - c*d := by
  simp [Complex.normSq_apply, ρ]
  linear_combination c^2 / 4 * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)

private lemma rho_re (a b c d : ℝ) :
    (((a:ℂ)*ρ + b) / ((c:ℂ)*ρ + d)).re =
      (2*a*c + 2*b*d - a*d - b*c) / (2 * (c^2 + d^2 - c*d)) := by
  rw [Complex.div_re, rho_norm, ← add_div]
  have h : ((a:ℂ)*ρ + b).re * ((c:ℂ)*ρ + d).re +
      ((a:ℂ)*ρ + b).im * ((c:ℂ)*ρ + d).im = (2*a*c + 2*b*d - a*d - b*c)/2 := by
    simp [ρ]
    linear_combination a*c / 4 * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  rw [h, div_div]

private lemma rho_im (a b c d : ℝ) (h : a*d - b*c = 1) :
    (((a:ℂ)*ρ + b) / ((c:ℂ)*ρ + d)).im =
      (Real.sqrt 3 / 2) / (c^2 + d^2 - c*d) := by
  rw [Complex.div_im, rho_norm, ← sub_div]
  congr 1
  simp [ρ]
  linear_combination Real.sqrt 3 / 2 * h

private lemma rho_pow (c d : ℝ) (h : 2*d < c) :
    ((c:ℂ)*ρ + d)^6 = (((c^2 + d^2 - c*d)^3 : ℝ) : ℂ) *
      cexp (6 * (Real.arctan (c * Real.sqrt 3 / (2*d-c)) : ℂ) * I) := by
  let w := (c:ℂ)*ρ + d
  have hr : 0 < (-w).re := by simp [w, ρ]; linarith
  have ha : Real.arctan (c * Real.sqrt 3 / (2*d-c)) = (-w).arg := by
    have he : c * Real.sqrt 3 / (2*d-c) = (-w).im / (-w).re := by
      simp [w, ρ]
      rw [show -d + -(c * (-1 / 2)) = -(2*d-c)/2 by ring]
      field_simp [sub_ne_zero.mpr h.ne]
    rw [he, ← Complex.tan_arg, Real.arctan_tan (neg_pi_div_two_lt_arg_iff.mpr (.inl hr))
      (arg_lt_pi_div_two_iff.mpr (.inl hr))]
  have hn : ‖-w‖^6 = (c^2 + d^2 - c*d)^3 := by
    rw [norm_neg, show 6 = 2*3 by rfl, pow_mul, ← normSq_eq_norm_sq, rho_norm]
  have he := congrArg (fun z : ℂ => z^6) (Complex.norm_mul_exp_arg_mul_I (-w))
  rw [mul_pow, ← ofReal_pow, hn, ← Complex.exp_nat_mul, Even.neg_pow (by decide : Even 6)] at he
  rw [ha]
  simpa only [Nat.cast_ofNat, mul_assoc] using he.symm

private def phase (n l : ℕ) (cd : ℕ × ℕ) : ℝ :=
  let ab := ch11Bezout cd.1 cd.2
  Real.cos (((ab.1 * cd.2 + ab.2 * cd.1 - 2 * ab.1 * cd.1 -
    2 * ab.2 * cd.2 + (l : ℤ) : ℤ) : ℝ) * ((n:ℤ) : ℝ) * π / l -
    6 * Real.arctan ((cd.1 : ℝ) * Real.sqrt 3 / (2 * (cd.2 : ℝ) - cd.1)))

private lemma mass_rep (n l c d : ℕ) (h : (c,d) ∈ ch11EReps l) :
    mass n (rowOf ⟨l, ⟨(c,d), h⟩⟩) =
      (-1:ℝ) ^ (n:ℤ) * phase n l (c,d) / (l:ℝ)^3 * Real.exp ((n:ℝ) * π * Real.sqrt 3 / l) := by
  obtain ⟨hd, hc, hl, hp⟩ := (mem_reps ..).mp h
  let a := (ch11Bezout c d).1
  let b := (ch11Bezout c d).2
  have det : a*d - b*c = (1:ℤ) := bezout_det (by omega) hp
  have hdet : (a:ℝ)*d - b*c = 1 := by exact_mod_cast det
  have hnorm : (c:ℝ)^2 + d^2 - c*d = l := sub_eq_iff_eq_add.mpr (by exact_mod_cast hl)
  have hne : (l:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := rep_large h; omega)
  rw [mass, term_matrix n _ a b c d rfl rfl det]
  have he := valAt_re n ((a:ℝ)* (ρ:ℂ) + (b:ℝ)) ((c:ℝ)*(ρ:ℂ)+(d:ℝ)) _ _
    (rho_pow c d (by exact_mod_cast hc))
  rw [rho_re, rho_im _ _ _ _ hdet, hnorm] at he
  push_cast at he
  rw [Int.cast_natCast, Int.cast_natCast, he]
  congr 2
  · unfold phase
    dsimp only
    change _ = (-1:ℝ) ^ (n:ℤ) * Real.cos
      (((a*d + b*c - 2*a*c - 2*b*d + (l:ℤ) : ℤ) : ℝ) * ((n:ℤ):ℝ) * π / l -
        6 * Real.arctan ((c:ℝ) * Real.sqrt 3 / (2*d-c)))
    push_cast
    rw [show (((a:ℝ)*d + b*c - 2*a*c - 2*b*d + l) * n * π / l -
        6 * Real.arctan ((c:ℝ)*Real.sqrt 3 / (2*d-c))) =
        (-2 * π * n * ((2*(a:ℝ)*c + 2*b*d - a*d - b*c) / (2*l)) -
          6 * Real.arctan ((c:ℝ)*Real.sqrt 3 / (2*d-c))) + n*π by field_simp; ring,
      Real.cos_add_nat_mul_pi, zpow_natCast, ← mul_assoc, ← mul_pow]
    norm_num
  · ring

private lemma boundary_re (n : ℕ) (a b c d s : ℝ) (h : a*d - b*c = 1)
    (hre : (2*a*c + 2*b*d - a*d - b*c) / (2 * (c^2 + d^2 - c*d)) = 1/2)
    (hw : ((c:ℂ)*ρ + d)^6 = (s:ℂ)) :
    (valAt n ((a:ℂ)*ρ+b) ((c:ℂ)*ρ+d)).re =
      (-1:ℝ)^n / s * Real.exp (n * π * Real.sqrt 3 / (c^2+d^2-c*d)) := by
  rw [valAt_re n _ _ s 0 (by simp [hw]), rho_re, rho_im _ _ _ _ h, hre,
    show -2 * π * n * (1/2) - 6*0 = -(n*π) by ring, Real.cos_neg, Real.cos_nat_mul_pi]
  congr 2
  ring

private lemma mass_one (n : ℕ) :
    mass n vOne = (-1:ℝ)^n * Real.exp (n * π * Real.sqrt 3) := by
  have h : (ρ:ℂ)^6 = 1 := by
    have h3 : (ρ:ℂ)^3 = 1 := by linear_combination ((ρ:ℂ)-1) * ρ_sq
    rw [show 6 = 3*2 by rfl, pow_mul, h3, one_pow]
  rw [mass, term_matrix n _ 0 (-1) 1 0 rfl rfl (by decide)]
  simpa using boundary_re n 0 (-1) 1 0 1 (by norm_num) (by norm_num) (by simp [h])

private lemma mass_three (n : ℕ) :
    mass n vThree = (-1:ℝ)^n / (-27) * Real.exp (n * π * Real.sqrt 3 / 3) := by
  have h : (2*(ρ:ℂ)+1)^6 = -27 := by
    have h2 : (2*(ρ:ℂ)+1)^2 = -3 := by linear_combination 4 * ρ_sq
    rw [show 6 = 2*3 by rfl, pow_mul, h2]; norm_num
  rw [mass, term_matrix n _ 1 0 2 1 rfl rfl (by decide)]
  simpa [show (2:ℝ)^2 + 1 - 2 = 3 by norm_num] using
    boundary_re n 1 0 2 1 (-27) (by norm_num) (by norm_num) (by simp [h])

private def grouped (n l : ℕ) :=
  (-1:ℝ) ^ (n:ℤ) * (∑ cd ∈ ch11EReps l, phase n l cd) / (l:ℝ)^3 *
    Real.exp ((n:ℝ) * π * Real.sqrt 3 / l)

private lemma grouped_sum (n : ℕ) : HasSum (grouped n) (∑' v, innerMass n v) := by
  apply (rowOf_sum n).sigma
  intro l
  rw [grouped, ← Finset.sum_coe_sort, Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
  refine (hasSum_fintype _).congr_fun ?_
  rintro ⟨⟨c,d⟩,h⟩
  exact mass_rep n l c d h

private lemma grouped_small (n l : ℕ) (h : l ≤ 3) : grouped n l = 0 := by
  have he : ch11EReps l = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun ⟨_,_⟩ hm =>
    (not_lt_of_ge h) (rep_large hm)
  simp [grouped, he]

private lemma residue_sum (n : ℕ) :
    HasSum (ch11ETerm 3 (n:ℤ)) (∑' v, sector n v) := by
  rw [sector_split]
  refine (((hasSum_ite_eq 1 (mass n vOne)).add (hasSum_ite_eq 3 (mass n vThree))).add
    ((grouped_sum n).mul_left 2)).congr_fun fun l => ?_
  by_cases h0 : l = 0
  · subst l; simp [ch11ETerm, grouped_small _ _ (by decide : 0 ≤ 3)]
  by_cases h1 : l = 1
  · subst l; simp [ch11ETerm, ch11EWeight, grouped_small _ _ (by decide : 1 ≤ 3), mass_one]
  by_cases h3 : l = 3
  · subst l
    norm_num [ch11ETerm, ch11EWeight, grouped_small _ _ (by decide : 3 ≤ 3), mass_three]
    ring
  simp only [ch11ETerm, h0, h1, h3, ↓reduceIte, ch11EWeight, grouped, Int.cast_natCast,
    zero_add, phase]
  ring

theorem solution(n : ℕ) :
  ch11GValid ∧ HasSum (fun mu : ℕ => 3 / ch11G * ch11ETerm 3 (n : ℤ) mu)
    (((ch11QuotCoeff (1) (ch11QTrunc n) n : ℤ) : ℝ)) := by
  refine ⟨valid, ?_⟩
  have he : 3 / ch11G * (∑' v, sector n v) = (ch11QuotCoeff 1 (ch11QTrunc n) n : ℝ) := by
    field_simp [valid.2.ne']
    linarith [sector_sum n]
  rw [← he]
  exact (residue_sum n).mul_left _
