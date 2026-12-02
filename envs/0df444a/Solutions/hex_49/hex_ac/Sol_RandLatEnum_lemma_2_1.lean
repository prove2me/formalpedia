-- Prove2me | solution 1 for RandLatEnum.lemma_2_1
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T03:25:17.418563+00:00
-- url     : https://prove2.me/submissions/c4627df1-231e-457a-97a9-88f37b0cd87f

import Mathlib
import Definitions.hex_49.hex_e5.Def_KannanLattice_Core_Lattice
import Definitions.hex_fa.hex_8c.Def_RandLatEnum_rGH
import Definitions.hex_22.hex_bc.Def_RandLatEnum_unitBallVol

section
open MeasureTheory InnerProductSpace Module

namespace RandLatEnum.Dev.L21Mink

lemma gs_map {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (φ : E →ₗᵢ[ℝ] F) {n : ℕ}
    (f : Fin n → E) (i : Fin n) :
    gramSchmidt ℝ (fun j => φ (f j)) i = φ (gramSchmidt ℝ f i) := by
  induction i using WellFoundedLT.induction with
  | _ i ih =>
    rw [gramSchmidt_def, gramSchmidt_def, map_sub, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [ih j (Finset.mem_Iio.1 hj), Submodule.starProjection_singleton,
      Submodule.starProjection_singleton, map_smul, LinearIsometry.inner_map_map,
      LinearIsometry.norm_map]

lemma inner_gsNormed_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    (f : Fin n → E) (i : Fin n) :
    inner ℝ (gramSchmidtNormed ℝ f i) (f i) = ‖gramSchmidt ℝ f i‖ := by
  have h := gramSchmidt_def'' ℝ f i
  have h1 : inner ℝ (gramSchmidt ℝ f i) (f i) = ‖gramSchmidt ℝ f i‖ ^ 2 := by
    conv_lhs => rw [h]
    rw [inner_add_right, inner_sum, Finset.sum_eq_zero, add_zero, real_inner_self_eq_norm_sq]
    intro j hj
    rw [inner_smul_right, gramSchmidt_orthogonal ℝ f (Finset.mem_Iio.1 hj).ne', mul_zero]
  by_cases h0 : gramSchmidt ℝ f i = 0
  · simp [gramSchmidtNormed, h0]
  · rw [gramSchmidtNormed, real_inner_smul_left, h1]
    have : 0 < ‖gramSchmidt ℝ f i‖ := norm_pos_iff.2 h0
    simp only [RCLike.ofReal_real_eq_id, id]
    field_simp


lemma mink_gen {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {d : ℕ} (B : Basis (Fin d) ℝ E)
    (o : OrthonormalBasis (Fin d) ℝ E) (R : ℝ)
    (hR : ENNReal.ofReal |o.toBasis.det B| * 2 ^ d < volume (Metric.ball (0 : E) R)) :
    ∃ x ∈ Submodule.span ℤ (Set.range B), x ≠ 0 ∧ ‖x‖ < R := by
  have hfin : finrank ℝ E = d := by simpa using finrank_eq_card_basis B
  have hF := ZSpan.isAddFundamentalDomain B (volume : Measure E)
  have hvol : volume (ZSpan.fundamentalDomain B) = ENNReal.ofReal |o.toBasis.det B| := by
    rw [ZSpan.measure_fundamentalDomain B volume o.toBasis,
      measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped o.toBasis volume)]
    have := o.volume_parallelepiped
    rw [OrthonormalBasis.coe_toBasis] at *
    simp [this]
  have : Countable (Submodule.span ℤ (Set.range B)).toAddSubgroup :=
    inferInstanceAs (Countable (Submodule.span ℤ (Set.range B)))
  obtain ⟨x, hx0, hx⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
    (L := (Submodule.span ℤ (Set.range B)).toAddSubgroup) (s := Metric.ball (0 : E) R)
    hF (fun x hx => by simpa using hx) (convex_ball _ _)
    (by rw [hvol, hfin]; exact hR)
  refine ⟨x, x.2, fun h => hx0 (Subtype.ext h), ?_⟩
  simpa using hx


lemma sqrtpi_eq (d : ℕ) :
    Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1) = unitBallVol d := by
  unfold unitBallVol
  rw [add_comm (1 : ℝ), Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le,
    show (1 / 2 : ℝ) * d = d / 2 by ring]

lemma latticeDet_pos {d k : ℕ} (b : Fin d → EuclideanSpace ℝ (Fin k))
    (hb : LinearIndependent ℝ b) : 0 < KannanLattice.Core.latticeDet b :=
  Finset.prod_pos fun j _ => norm_pos_iff.2 (gramSchmidt_ne_zero j hb)

lemma lambdaOne_le_of_ball {d k : ℕ} (b : Fin d → EuclideanSpace ℝ (Fin k)) (hd : 1 ≤ d)
    (hb : LinearIndependent ℝ b) (R : ℝ) (hR : 0 < R)
    (hlt : 2 ^ d * KannanLattice.Core.latticeDet b < R ^ d * unitBallVol d) :
    KannanLattice.Core.lambdaOne
      (KannanLattice.Core.lattice b : Set (EuclideanSpace ℝ (Fin k))) ≤ R := by
  set E := Submodule.span ℝ (Set.range b) with hE
  let B : Basis (Fin d) ℝ E := Basis.span hb
  have hB : ∀ i, ((B i : E) : EuclideanSpace ℝ (Fin k)) = b i := fun i => congrArg Subtype.val (Basis.span_apply hb i)
  have hfin : finrank ℝ E = d := by simpa using finrank_eq_card_basis B
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by rw [hfin]; omega)
  have hcard : finrank ℝ E = Fintype.card (Fin d) := by simpa using hfin
  let f : Fin d → E := fun i => B i
  let o := gramSchmidtOrthonormalBasis hcard f
  have hfli : LinearIndependent ℝ f := B.linearIndependent
  have hdet : |o.toBasis.det B| = KannanLattice.Core.latticeDet b := by
    have h1 : o.toBasis.det B = ∏ i, inner ℝ (o i) (f i) := gramSchmidtOrthonormalBasis_det hcard f
    have h2 : ∀ i, inner ℝ (o i) (f i) = KannanLattice.Core.gsLen b i := by
      intro i
      have hne : gramSchmidtNormed ℝ f i ≠ 0 := by
        have := gramSchmidtNormed_unit_length i hfli
        intro h; rw [h] at this; simp at this
      rw [gramSchmidtOrthonormalBasis_apply hcard hne, inner_gsNormed_self]
      unfold KannanLattice.Core.gsLen
      have := gs_map E.subtypeₗᵢ f i
      have hb' : (fun j => E.subtypeₗᵢ (f j)) = b := funext hB
      rw [hb'] at this
      rw [this]
      simp
    rw [h1, Finset.prod_congr rfl fun i _ => h2 i]
    exact abs_of_pos (latticeDet_pos b hb)
  have hDpos := latticeDet_pos b hb
  obtain ⟨x, hxL, hx0, hxR⟩ := mink_gen B o R (by
    rw [hdet, InnerProductSpace.volume_ball, hfin, sqrtpi_eq]
    have : ENNReal.ofReal (R ^ d * unitBallVol d) =
        ENNReal.ofReal R ^ d * ENNReal.ofReal (unitBallVol d) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hR.le]
    rw [← this]
    have h2 : (2 : ENNReal) ^ d = ENNReal.ofReal (2 ^ d) := by
      rw [ENNReal.ofReal_pow (by norm_num)]; simp
    rw [h2, ← ENNReal.ofReal_mul hDpos.le, ENNReal.ofReal_lt_ofReal_iff (lt_trans (by positivity) hlt)]
    linarith)
  have hxmem : ((x : E) : EuclideanSpace ℝ (Fin k)) ∈
      (KannanLattice.Core.lattice b : Set (EuclideanSpace ℝ (Fin k))) := by
    have : Submodule.span ℤ (Set.range B) ≤
        (KannanLattice.Core.lattice b).comap ((E.subtype).restrictScalars ℤ) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      show ((B i : E) : EuclideanSpace ℝ (Fin k)) ∈ KannanLattice.Core.lattice b
      rw [hB]
      exact Submodule.subset_span ⟨i, rfl⟩
    exact this hxL
  have hxne : ((x : E) : EuclideanSpace ℝ (Fin k)) ≠ 0 := fun h => hx0 (Subtype.ext h)
  calc KannanLattice.Core.lambdaOne _ ≤ ‖((x : E) : EuclideanSpace ℝ (Fin k))‖ := by
        apply csInf_le
        · exact ⟨0, by rintro _ ⟨v, _, rfl⟩; exact norm_nonneg _⟩
        · exact ⟨_, ⟨hxmem, hxne⟩, rfl⟩
    _ ≤ R := by simpa using hxR.le


lemma unitBallVol_pos (d : ℕ) : 0 < unitBallVol d := by
  unfold unitBallVol
  exact div_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos (by positivity))

end RandLatEnum.Dev.L21Mink

open RandLatEnum.Dev.L21Mink in
theorem minkowski_bound (d k : ℕ) (b : Fin d → EuclideanSpace ℝ (Fin k)) (hd : 1 ≤ d)
    (hb : LinearIndependent ℝ b) :
    KannanLattice.Core.lambdaOne
      (KannanLattice.Core.lattice b : Set (EuclideanSpace ℝ (Fin k))) /
        KannanLattice.Core.latticeDet b ^ ((1 : ℝ) / d) ≤ 2 * RandLatEnum.rGH d := by
  have hD := latticeDet_pos b hb
  have hV := unitBallVol_pos d
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  set D := KannanLattice.Core.latticeDet b with hDdef
  set V := RandLatEnum.unitBallVol d with hVdef
  have hDr : 0 < D ^ ((1 : ℝ) / d) := Real.rpow_pos_of_pos hD _
  have key : KannanLattice.Core.lambdaOne
      (KannanLattice.Core.lattice b : Set (EuclideanSpace ℝ (Fin k))) ≤
        2 * (D / V) ^ ((1 : ℝ) / d) := by
    apply le_of_forall_gt_imp_ge_of_dense
    intro R hR
    have hR0 : 0 < R := lt_of_le_of_lt (by positivity) hR
    refine lambdaOne_le_of_ball b hd hb R hR0 ?_
    have h1 : (2 * (D / V) ^ ((1 : ℝ) / d)) ^ d = 2 ^ d * (D / V) := by
      rw [mul_pow, ← Real.rpow_natCast ((D / V) ^ ((1 : ℝ) / d)) d, ← Real.rpow_mul (by positivity)]
      rw [show (1 : ℝ) / d * d = 1 by field_simp, Real.rpow_one]
    have h2 : (2 * (D / V) ^ ((1 : ℝ) / d)) ^ d < R ^ d :=
      pow_lt_pow_left₀ hR (by positivity) (by omega)
    rw [h1] at h2
    have := mul_lt_mul_of_pos_right h2 hV
    rwa [mul_assoc, div_mul_cancel₀ _ hV.ne'] at this
  have e : (D / V) ^ ((1 : ℝ) / d) = D ^ ((1 : ℝ) / d) * RandLatEnum.rGH d := by
    unfold RandLatEnum.rGH
    rw [Real.div_rpow hD.le hV.le, div_eq_mul_inv, ← Real.rpow_neg hV.le, ← hVdef]
    congr 2
    ring
  rw [div_le_iff₀ hDr]
  calc _ ≤ _ := key
    _ = _ := by rw [e]; ring
end

section
open MeasureTheory

namespace RandLatEnum.Dev.L21

lemma xlogx_aux (a b : ℝ) (hb : 1 ≤ b) (hba : b ≤ a) (ha2 : a ≤ 2 * b) (h1 : a - b ≤ 1) :
    a * Real.log a - b * Real.log b ≤ 2 + Real.log b := by
  have hbpos : 0 < b := by linarith
  have hapos : 0 < a := by linarith
  have hl : Real.log a - Real.log b ≤ (a - b) / b := by
    rw [← Real.log_div hapos.ne' hbpos.ne']
    have := Real.log_le_sub_one_of_pos (div_pos hapos hbpos)
    have e : a / b - 1 = (a - b) / b := by field_simp
    linarith
  have hab2 : a / b ≤ 2 := by rw [div_le_iff₀ hbpos]; linarith
  have hab0 : 0 ≤ a / b := by positivity
  have hlogb : 0 ≤ Real.log b := Real.log_nonneg hb
  have h3 : a * (Real.log a - Real.log b) ≤ 2 := by
    calc a * (Real.log a - Real.log b) ≤ a * ((a - b) / b) :=
          mul_le_mul_of_nonneg_left hl hapos.le
      _ = (a / b) * (a - b) := by field_simp
      _ ≤ (a / b) * 1 := mul_le_mul_of_nonneg_left h1 hab0
      _ ≤ 2 := by linarith
  have h4 : (a - b) * Real.log b ≤ Real.log b := by nlinarith
  nlinarith

lemma stir_bounds (n : ℕ) (hn : 1 ≤ n) :
    ((n : ℝ) * Real.log n - n ≤ Real.log (n.factorial)) ∧
    Real.log (n.factorial) ≤ (n : ℝ) * Real.log n - n + 1 / 2 * Real.log (2 * n) + 1 := by
  have hn0 : n ≠ 0 := by omega
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hf := Stirling.log_stirlingSeq_formula n
  have hlog : Real.log ((n : ℝ) / Real.exp 1) = Real.log n - 1 := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_exp]
  rw [hlog] at hf
  have hpi : 1 ≤ Real.sqrt Real.pi := by
    rw [Real.one_le_sqrt]; linarith [Real.pi_gt_three]
  have hlo : 1 ≤ Stirling.stirlingSeq n := hpi.trans (Stirling.sqrt_pi_le_stirlingSeq hn0)
  have hhi : Stirling.stirlingSeq n ≤ Real.exp 1 := by
    have h := Stirling.stirlingSeq'_antitone (show 0 ≤ n - 1 by omega)
    simp only [Function.comp, Nat.succ_eq_add_one, Nat.sub_add_cancel hn] at h
    rw [Stirling.stirlingSeq_one] at h
    refine h.trans ?_
    have : (1:ℝ) ≤ Real.sqrt 2 := by rw [Real.one_le_sqrt]; norm_num
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.exp_pos 1]
  have l1 : 0 ≤ Real.log (Stirling.stirlingSeq n) := Real.log_nonneg hlo
  have l2 : Real.log (Stirling.stirlingSeq n) ≤ 1 := by
    have := Real.log_le_log (by linarith) hhi
    rwa [Real.log_exp] at this
  have l3 : 0 ≤ Real.log (2 * n) := Real.log_nonneg (by linarith)
  constructor <;> nlinarith

lemma gamma_bound (x : ℝ) (hx : 1 ≤ x) :
    |Real.log (Real.Gamma (1 + x)) - (x * Real.log x - x)| ≤ 3 + 2 * Real.log (4 * x) := by
  set m := ⌊x⌋₊ with hmdef
  have hm1 : 1 ≤ m := Nat.le_floor (by simpa using hx)
  have hmx : (m : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hxm : x < m + 1 := Nat.lt_floor_add_one x
  have hm1r : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hxpos : 0 < x := by linarith
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx
  have hG := Real.Gamma_strictMonoOn_Ici.monotoneOn
  have gpos : 0 < Real.Gamma (1 + x) := Real.Gamma_pos_of_pos (by linarith)
  have lo : ((m.factorial : ℕ) : ℝ) ≤ Real.Gamma (1 + x) := by
    have := hG (show (1 + (m:ℝ)) ∈ Set.Ici (2:ℝ) from by simp; linarith)
      (show (1 + x) ∈ Set.Ici (2:ℝ) from by simp; linarith) (by linarith)
    rwa [add_comm 1 (m:ℝ), Real.Gamma_nat_eq_factorial] at this
  have hi : Real.Gamma (1 + x) ≤ (((m + 1).factorial : ℕ) : ℝ) := by
    have := hG (show (1 + x) ∈ Set.Ici (2:ℝ) from by simp; linarith)
      (show (((m + 1 : ℕ) : ℝ) + 1) ∈ Set.Ici (2:ℝ) from by simp; linarith)
      (by push_cast; linarith)
    rwa [Real.Gamma_nat_eq_factorial] at this
  have llo := Real.log_le_log (by exact_mod_cast Nat.factorial_pos m) lo
  have lhi := Real.log_le_log gpos hi
  have s1 := stir_bounds m hm1
  have s2 := stir_bounds (m + 1) (by omega)
  push_cast at s2 lhi
  have a1 := xlogx_aux x m hm1r hmx (by linarith) (by linarith)
  have a2 := xlogx_aux (m + 1) x hx hxm.le (by linarith) (by linarith)
  have lm : Real.log m ≤ Real.log x := Real.log_le_log (by linarith) hmx
  have l4 : Real.log (2 * ((m : ℝ) + 1)) ≤ Real.log (4 * x) :=
    Real.log_le_log (by positivity) (by linarith)
  have l5 : Real.log x ≤ Real.log (4 * x) := Real.log_le_log hxpos (by linarith)
  have l6 : 0 ≤ Real.log x := hlogx
  rw [abs_le]
  constructor <;> nlinarith [s1.1, s1.2, s2.1, s2.2]


lemma cube_le_vol (d : ℕ) (hd : 1 ≤ d) :
    (2 / Real.sqrt d) ^ d ≤ RandLatEnum.unitBallVol d := by
  have : NeZero d := ⟨by omega⟩
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hs : 0 < Real.sqrt d := Real.sqrt_pos.mpr hdpos
  set a : ℝ := 1 / Real.sqrt d with ha
  have hapos : 0 < a := by positivity
  let E := EuclideanSpace ℝ (Fin d)
  have hball := EuclideanSpace.volume_ball (ι := Fin d) (0 : E) 1
  have hsub : (Set.pi Set.univ fun _ : Fin d => Set.Ioo (-a) a) ⊆
      (WithLp.toLp 2) ⁻¹' (Metric.ball (0 : E) 1) := by
    intro x hx
    simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right]
    rw [EuclideanSpace.norm_eq]
    rw [Real.sqrt_lt' (by norm_num)]
    have : ∀ i, ‖(WithLp.toLp 2 x : E) i‖ ^ 2 < a ^ 2 := by
      intro i
      have h := hx i (Set.mem_univ i)
      simp only [Set.mem_Ioo] at h
      have : |x i| < a := abs_lt.mpr h
      simp only [Real.norm_eq_abs]
      exact pow_lt_pow_left₀ this (abs_nonneg _) (by norm_num)
    calc ∑ i, ‖(WithLp.toLp 2 x : E) i‖ ^ 2 < ∑ _i : Fin d, a ^ 2 :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => this i)
      _ = d * a ^ 2 := by simp
      _ = 1 ^ 2 := by
          rw [ha, div_pow, Real.sq_sqrt hdpos.le]; field_simp
  have hmono := measure_mono (μ := volume) hsub
  rw [(PiLp.volume_preserving_toLp (Fin d)).measure_preimage
    (measurableSet_ball.nullMeasurableSet)] at hmono
  rw [volume_pi_pi] at hmono
  simp only [Real.volume_Ioo, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hmono
  rw [hball] at hmono
  simp only [ENNReal.ofReal_one, one_pow, one_mul, Fintype.card_fin] at hmono
  have h2 : (a - -a) = 2 / Real.sqrt d := by rw [ha]; ring
  rw [h2, ← ENNReal.ofReal_pow (by positivity)] at hmono
  have hV : RandLatEnum.unitBallVol d = Real.sqrt Real.pi ^ d / Real.Gamma (d / 2 + 1) := by
    unfold RandLatEnum.unitBallVol
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le, add_comm 1]
    congr 2
    ring
  rw [← hV] at hmono
  have hVnn : 0 ≤ RandLatEnum.unitBallVol d := by
    unfold RandLatEnum.unitBallVol
    have : 0 < Real.Gamma (1 + (d:ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
    positivity
  exact (ENNReal.ofReal_le_ofReal_iff hVnn).mp hmono

theorem two_rGH_le_sqrt (d : ℕ) (hd : 1 ≤ d) : 2 * RandLatEnum.rGH d ≤ Real.sqrt d := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hs : 0 < Real.sqrt d := Real.sqrt_pos.mpr hdpos
  have hW : 0 < (2 / Real.sqrt d) ^ d := by positivity
  have h1 := cube_le_vol d hd
  have h2 : RandLatEnum.unitBallVol d ^ (-(1:ℝ) / d) ≤ ((2 / Real.sqrt d) ^ d) ^ (-(1:ℝ) / d) :=
    Real.rpow_le_rpow_of_nonpos hW h1 (by
      have : (0:ℝ) ≤ 1 / d := by positivity
      rw [neg_div]; linarith)
  have h3 : ((2 / Real.sqrt d) ^ d) ^ (-(1:ℝ) / d) = Real.sqrt d / 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have : (d : ℝ) * (-(1:ℝ) / d) = -1 := by field_simp
    rw [this, Real.rpow_neg_one]; field_simp
  unfold RandLatEnum.rGH
  linarith


lemma log_rGH_eq (d : ℕ) (hd : 1 ≤ d) :
    Real.log (RandLatEnum.rGH d) =
      -(1 / (d : ℝ)) * ((d : ℝ) / 2 * Real.log Real.pi - Real.log (Real.Gamma (1 + (d : ℝ) / 2))) := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hg : 0 < Real.Gamma (1 + (d : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  unfold RandLatEnum.rGH RandLatEnum.unitBallVol
  rw [Real.log_rpow (by positivity), Real.log_div (by positivity) hg.ne',
    Real.log_rpow Real.pi_pos]
  ring

lemma err_bound (d : ℕ) (hd : 2 ≤ d) :
    |Real.log (RandLatEnum.rGH d) - 1 / 2 * Real.log (d / (2 * Real.pi * Real.exp 1))| ≤
      (3 + 2 * Real.log (2 * d)) / d := by
  have hdr : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hb := gamma_bound ((d : ℝ) / 2) (by linarith)
  have e1 : 4 * ((d : ℝ) / 2) = 2 * d := by ring
  rw [e1] at hb
  rw [log_rGH_eq d (by omega)]
  have hl : Real.log ((d : ℝ) / (2 * Real.pi * Real.exp 1)) =
      Real.log d - Real.log 2 - Real.log Real.pi - 1 := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) Real.pi_pos.ne', Real.log_exp]
    ring
  have hl2 : Real.log ((d : ℝ) / 2) = Real.log d - Real.log 2 := Real.log_div hdpos.ne' (by norm_num)
  rw [hl]
  rw [hl2] at hb
  have key : -(1 / (d : ℝ)) * ((d : ℝ) / 2 * Real.log Real.pi -
        Real.log (Real.Gamma (1 + (d : ℝ) / 2))) -
      1 / 2 * (Real.log d - Real.log 2 - Real.log Real.pi - 1) =
      (Real.log (Real.Gamma (1 + (d : ℝ) / 2)) -
        ((d : ℝ) / 2 * (Real.log d - Real.log 2) - (d : ℝ) / 2)) / d := by
    field_simp
    ring
  rw [key, abs_div, abs_of_pos hdpos]
  exact div_le_div_of_nonneg_right hb hdpos.le

theorem rGH_asymp : Filter.Tendsto (fun d : ℕ => Real.log (RandLatEnum.rGH d) - 1 / 2 * Real.log (d / (2 * Real.pi * Real.exp 1))) Filter.atTop (nhds 0) := by
  have hlog : Filter.Tendsto (fun d : ℕ => Real.log (d : ℝ) / (d : ℝ)) Filter.atTop (nhds 0) := by
    have := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h2 := this.comp tendsto_natCast_atTop_atTop
    refine h2.congr (fun d => ?_)
    simp
  have hinv : Filter.Tendsto (fun d : ℕ => 1 / (d : ℝ)) Filter.atTop (nhds 0) := by
    exact tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)
  have hup : Filter.Tendsto (fun d : ℕ => (3 + 2 * Real.log 2) * (1 / (d : ℝ)) +
      2 * (Real.log (d : ℝ) / (d : ℝ))) Filter.atTop (nhds 0) := by
    simpa using (hinv.const_mul (3 + 2 * Real.log 2)).add (hlog.const_mul 2)
  refine squeeze_zero_norm' ?_ hup
  filter_upwards [Filter.eventually_ge_atTop 2] with d hd
  rw [Real.norm_eq_abs]
  refine (err_bound d hd).trans (le_of_eq ?_)
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  rw [Real.log_mul (by norm_num) hdpos.ne']
  field_simp
  ring

end RandLatEnum.Dev.L21
end

section
namespace RandLatEnum

open Filter Topology KannanLattice.Core

theorem chk_lemma_2_1 :
    (∀ (d k : ℕ) (b : Fin d → EuclideanSpace ℝ (Fin k)), 1 ≤ d → LinearIndependent ℝ b →
      lambdaOne (lattice b : Set (EuclideanSpace ℝ (Fin k))) / latticeDet b ^ ((1 : ℝ) / d)
          ≤ 2 * rGH d ∧
        2 * rGH d ≤ Real.sqrt d) ∧
    Tendsto (fun d : ℕ => Real.log (rGH d) - 1 / 2 * Real.log (d / (2 * Real.pi * Real.exp 1)))
      atTop (𝓝 0) :=
  ⟨fun d k b hd hb => ⟨minkowski_bound d k b hd hb, Dev.L21.two_rGH_le_sqrt d hd⟩,
    Dev.L21.rGH_asymp⟩

end RandLatEnum
end

theorem solution : type_of% @RandLatEnum.chk_lemma_2_1 := @RandLatEnum.chk_lemma_2_1
