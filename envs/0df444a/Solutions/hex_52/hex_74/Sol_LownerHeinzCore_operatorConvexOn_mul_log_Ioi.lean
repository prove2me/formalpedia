-- Prove2me | solution 1 for LownerHeinzCore.operatorConvexOn_mul_log_Ioi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:44:53.933733+00:00
-- url     : https://prove2.me/submissions/74e40eae-3467-4c31-8ede-9eae139aa68a

import Definitions.hex_c4.hex_ba.Def_Quantum_TraceInequality_LownerHeinz_NegPow
import Definitions.hex_5b.hex_27.Def_Quantum_TraceInequality_LownerHeinz_Log
import Theorems.hex_f0.hex_42.Thm_LownerHeinzCore_cfcR_log_le_cfcR_log_of_le
import Theorems.hex_54.hex_75.Thm_LownerHeinzCore_OperatorAntitoneOn_mono
import Theorems.hex_9a.hex_97.Thm_LownerHeinzCore_OperatorConcaveOn_mono
import Theorems.hex_c1.hex_04.Thm_LownerHeinzCore_OperatorConvexOn_mono
import Theorems.hex_6f.hex_91.Thm_LownerHeinzCore_OperatorMonotoneOn_mono
import Theorems.hex_ec.hex_32.Thm_LownerHeinzCore_isSelfAdjoint_convexCombo
import Theorems.hex_04.hex_07.Thm_LownerHeinzCore_operatorConcaveOn_rpow_Ici
import Theorems.hex_97.hex_6b.Thm_LownerHeinzCore_operatorConvexOn_rpow_Ici
import Theorems.hex_38.hex_42.Thm_LownerHeinzCore_spectrum_convexCombo_Ioi

attribute [local gcongr] LownerHeinzCore.cfcR_log_le_cfcR_log_of_le
section
namespace LownerHeinzCore
universe u
open CFC
section LogLimit
variable {𝓐 : Type u}
variable [CStarAlgebra 𝓐] [PartialOrder 𝓐] [StarOrderedRing 𝓐]
variable [Nontrivial 𝓐]
variable [NonnegSpectrumClass ℝ 𝓐]
open scoped Topology in
open Real Filter in
open Set in
/-- Locally uniform normalized-power approximation of the logarithm
(Carlen 2010, proof of Theorem 2.6, first limit in formula (2.8))

On the positive half-line, the scalar functions
$(p,x)\mapsto p^{-1}(x^p-1)$ converge locally uniformly to $\log x$ as $p\downarrow 0$.
The locally uniform strengthening is on the Lean side; the source gives only the matrix limit.

Proof: For a compact set $K\subset(0,\infty)$, the quantities
$\lVert\log x\rVert$ and $\lVert\log x\rVert^2$ are bounded on $K$.  Choose $p>0$ small
enough that $p$ is below both the reciprocal logarithmic bound and the $\varepsilon$-scaled
quadratic bound.  The scalar estimate
\[
  \left|p^{-1}(x^p-1)-\log x\right|\le p\,|\log x|^2
\]
follows from $x^p=\exp(p\log x)$ and the second-order bound for $\exp(y)-1-y$ when
$|y|\le 1$.  The chosen bounds make the right-hand side uniformly at most
$\varepsilon$ on $K$, proving locally uniform convergence.

Source: Eric Carlen, "Trace Inequalities and Quantum Entropy: An Introductory Course",
Contemporary Mathematics 529 (2010), 73–140, Theorem 2.6. Correspondence as an auxiliary lemma used
in the proof of this result. -/
private lemma real_tendstoLocallyUniformlyOn_rpow_sub_one_log :
    TendstoLocallyUniformlyOn (fun (p : ℝ) (x : ℝ) => p⁻¹ * (x ^ p - 1)) log
      (𝓝[>] 0) (Ioi 0) := by
  refine (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_Ioi).mpr ?_
  intro s hs hs'
  rw [Metric.uniformity_basis_dist_le.tendstoUniformlyOn_iff_of_uniformity]
  intro ε hε
  let pbound : ℝ := ε / (sSup ((fun x => ‖log x‖ ^ 2) '' s) + 1)
  have hxs : ∀ x ∈ s, x ≠ 0 := by grind
  have sSup_nonneg : 0 ≤ sSup ((fun x => ‖log x‖ ^ 2) '' s) := by
    refine Real.sSup_nonneg ?_
    grind [← sq_nonneg]
  have sSup_nonneg' : 0 ≤ sSup ((fun x => ‖log x‖) '' s) := by
    refine Real.sSup_nonneg ?_
    grind [← sq_nonneg]
  have pbound_pos : 0 < pbound := by positivity
  have h₁ : ∀ᶠ p : ℝ in 𝓝[>] 0, 0 < p ∧ p < pbound :=
    nhdsGT_basis 0 |>.mem_of_mem pbound_pos
  have h₂ : ∀ᶠ p : ℝ in 𝓝[>] 0, p ≤ 1 / (sSup ((fun x => ‖log x‖) '' s) + 1) :=
    Eventually.filter_mono nhdsWithin_le_nhds <| eventually_le_nhds (by positivity)
  have hcont : ContinuousOn (fun x => ‖log x‖ ^ 2) s := by
    fun_prop (disch := assumption)
  have hcont' : ContinuousOn (fun x => ‖log x‖) s := by
    fun_prop (disch := assumption)
  filter_upwards [h₁, h₂] with p ⟨hp₁, hp₂⟩ hp₃
  intro x hx
  have hx' : ‖p * log x‖ ≤ 1 := calc
    _ = p * ‖log x‖ := by grind [norm_mul, Real.norm_of_nonneg]
    _ ≤ 1 / (sSup ((fun y => ‖log y‖) '' s) + 1) * ‖log x‖ := by gcongr
    _ ≤ 1 / (‖log x‖ + 1) * ‖log x‖ := by
      gcongr
      refine le_csSup ?_ (by grind)
      grind [IsCompact.bddAbove, ← IsCompact.image_of_continuousOn]
    _ = ‖log x‖ / (‖log x‖ + 1) := by grind
    _ ≤ 1 := by rw [div_le_one₀] <;> grind [norm_nonneg]
  have hest : ‖p⁻¹ * (x ^ p - 1) - log x‖ ≤ p * ‖log x‖ ^ 2 := by
    have pinv_nonneg : 0 ≤ p⁻¹ := by grind [_root_.inv_nonneg]
    calc
      _ = ‖p⁻¹ * ((x ^ p - 1) - p * log x)‖ := by grind
      _ = p⁻¹ * ‖(rexp (p * log x) - 1) - p * log x‖ := by
        simp only [norm_mul, Real.norm_of_nonneg (r := p⁻¹) pinv_nonneg]
        congr
        rw [mul_comm, Real.exp_mul, Real.exp_log (by grind)]
      _ ≤ p⁻¹ * ‖p * log x‖ ^ 2 := by
        gcongr
        refine Real.norm_exp_sub_one_sub_id_le ?_
        simp only [hx']
      _ = p * ‖log x‖ ^ 2 := by
        simp only [norm_mul]
        grind [Real.norm_of_nonneg]
  rw [dist_eq_norm']
  calc
    _ ≤ p * ‖log x‖ ^ 2 := hest
    _ ≤ p * sSup ((fun x => ‖log x‖ ^ 2) '' s) := by
      gcongr
      refine le_csSup ?_ (by grind)
      grind [IsCompact.bddAbove, ← IsCompact.image_of_continuousOn]
    _ ≤ pbound * (sSup ((fun x => ‖log x‖ ^ 2) '' s) + 1) := by gcongr; grind
    _ = ε := by grind
omit [PartialOrder 𝓐] [StarOrderedRing 𝓐] [Nontrivial 𝓐] [NonnegSpectrumClass ℝ 𝓐] in
open scoped Topology in
open Filter in
open Set in
/-- Continuous-functional-calculus convergence of normalized powers to the logarithm
(Carlen 2010, proof of Theorem 2.6, first limit in formula (2.8))

If the real spectrum of $X$ is contained in $(0,\infty)$, then
$p^{-1}(X^p-I)$, interpreted by continuous functional calculus, converges to $\log X$ as
$p\downarrow 0$.

Proof: Apply the scalar locally uniform convergence of
`real_tendstoLocallyUniformlyOn_rpow_sub_one_log` to the compact spectrum of $X$, using the
assumed inclusion in $(0,\infty)$.  The continuous functional calculus is continuous under
uniform convergence on the spectrum, and for all sufficiently small positive $p$ the scalar
approximants are continuous there.

Source: Eric Carlen, "Trace Inequalities and Quantum Entropy: An Introductory Course",
Contemporary Mathematics 529 (2010), 73–140, Theorem 2.6. Correspondence as an auxiliary lemma used
in the proof of this result. -/
private lemma tendsto_cfcR_rpow_sub_one_log {X : 𝓐}
    (Xs : spectrum ℝ X ⊆ Set.Ioi (0 : ℝ)) :
    Tendsto (fun p : ℝ => cfcR (fun x : ℝ => p⁻¹ * (x ^ p - 1)) X) (𝓝[>] 0)
      (𝓝 (cfcR (fun x : ℝ => Real.log x) X)) := by
  dsimp [cfcR]
  refine tendsto_cfc_fun ?tendsto ?cont
  · have hmain := real_tendstoLocallyUniformlyOn_rpow_sub_one_log
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_Ioi] at hmain
    exact hmain (spectrum ℝ X) Xs (isCompact_iff_compactSpace.mpr inferInstance)
  · have hsmall : ∀ᶠ p : ℝ in 𝓝[>] 0, 0 < p ∧ p < 1 :=
      nhdsGT_basis 0 |>.mem_of_mem zero_lt_one
    filter_upwards [hsmall] with p hp
    fun_prop (disch := grind)
private lemma rpow_one_add_sub_id_scaled_operatorConvexOn_Ioi (q : ℝ)
    (hq : q ∈ Set.Ioo (-1 : ℝ) 1) (hq0 : q ≠ 0) :
    OperatorConvexOn (𝓐 := 𝓐) (Set.Ioi (0 : ℝ))
      (fun x : ℝ ↦ q⁻¹ * (x ^ ((1 : ℝ) + q) - x)) := by
  dsimp [OperatorConvexOn]
  intro A B u hA hB hu0 hu1 As Bs
  let p : ℝ := 1 + q
  have hp_pos : 0 < p := by dsimp [p]; linarith [hq.1]
  set C : 𝓐 := (1 - u) • A + u • B
  have hC : IsSelfAdjoint C := by simpa [C] using isSelfAdjoint_convexCombo u hA hB
  have hcalc (T : 𝓐) (hT : IsSelfAdjoint T) :
      cfcR (fun x : ℝ ↦ q⁻¹ * (x ^ p - x)) T =
        q⁻¹ • (cfcR (fun x : ℝ ↦ x ^ p) T - T) := by
    dsimp [cfcR]
    rw [cfc_const_mul (R := ℝ) (A := 𝓐) (p := IsSelfAdjoint)
      (r := q⁻¹) (f := fun x : ℝ ↦ x ^ p - x) (a := T)
      (hf := by fun_prop (disch := positivity))]
    rw [cfc_sub (R := ℝ) (A := 𝓐) (p := IsSelfAdjoint)
      (f := fun x : ℝ ↦ x ^ p) (g := fun x : ℝ ↦ x) (a := T)
      (hf := by fun_prop (disch := positivity)) (hg := continuousOn_id)]
    rw [cfc_id' (R := ℝ) (a := T) (ha := hT)]
  have hscaled :
      q⁻¹ • (cfcR (fun x : ℝ ↦ x ^ p) C - C) ≤
        q⁻¹ • ((1 - u) • (cfcR (fun x : ℝ ↦ x ^ p) A - A) +
          u • (cfcR (fun x : ℝ ↦ x ^ p) B - B)) := by
    by_cases hqpos : 0 < q
    · apply smul_le_smul_of_nonneg_left _ (inv_nonneg.mpr hqpos.le)
      calc
        cfcR (fun x : ℝ ↦ x ^ p) C - C ≤
            ((1 - u) • cfcR (fun x : ℝ ↦ x ^ p) A +
              u • cfcR (fun x : ℝ ↦ x ^ p) B) - C :=
          sub_le_sub_right
            ((operatorConvexOn_rpow_Ici (𝓐 := 𝓐) p
              ⟨by dsimp [p]; linarith, by dsimp [p]; linarith [hq.2]⟩)
              hA hB hu0 hu1 (As.trans Set.Ioi_subset_Ici_self)
                (Bs.trans Set.Ioi_subset_Ici_self)) C
        _ = (1 - u) • (cfcR (fun x : ℝ ↦ x ^ p) A - A) +
            u • (cfcR (fun x : ℝ ↦ x ^ p) B - B) := by subst C; module
    · have hqneg : q < 0 := lt_of_le_of_ne (le_of_not_gt hqpos) hq0
      apply smul_le_smul_of_nonpos_left _ (inv_nonpos.mpr hqneg.le)
      calc
        (1 - u) • (cfcR (fun x : ℝ ↦ x ^ p) A - A) +
            u • (cfcR (fun x : ℝ ↦ x ^ p) B - B) =
          ((1 - u) • cfcR (fun x : ℝ ↦ x ^ p) A +
            u • cfcR (fun x : ℝ ↦ x ^ p) B) - C := by subst C; module
        _ ≤ cfcR (fun x : ℝ ↦ x ^ p) C - C := sub_le_sub_right (by
          exact neg_le_neg_iff.mp (by
            simpa [C, cfcR, cfc_neg, smul_neg, neg_add, add_assoc, add_left_comm, add_comm] using
              (operatorConcaveOn_rpow_Ici (𝓐 := 𝓐) p
                ⟨by dsimp [p]; linarith [hq.1], by dsimp [p]; linarith⟩)
                hA hB hu0 hu1 (As.trans Set.Ioi_subset_Ici_self)
                  (Bs.trans Set.Ioi_subset_Ici_self))) C
  calc
    cfcR (fun x : ℝ ↦ q⁻¹ * (x ^ (1 + q) - x)) ((1 - u) • A + u • B) =
        q⁻¹ • (cfcR (fun x : ℝ ↦ x ^ p) C - C) := by simpa [p, C] using hcalc C hC
    _ ≤ q⁻¹ • ((1 - u) • (cfcR (fun x : ℝ ↦ x ^ p) A - A) +
          u • (cfcR (fun x : ℝ ↦ x ^ p) B - B)) := hscaled
    _ = (1 - u) • (q⁻¹ • (cfcR (fun x : ℝ ↦ x ^ p) A - A)) +
          u • (q⁻¹ • (cfcR (fun x : ℝ ↦ x ^ p) B - B)) := by module
    _ = (1 - u) • cfcR (fun x : ℝ ↦ q⁻¹ * (x ^ (1 + q) - x)) A +
          u • cfcR (fun x : ℝ ↦ q⁻¹ * (x ^ (1 + q) - x)) B := by
      rw [hcalc A hA, hcalc B hB]
omit [PartialOrder 𝓐] [StarOrderedRing 𝓐] [Nontrivial 𝓐] [NonnegSpectrumClass ℝ 𝓐] in
/-- Continuous-functional-calculus convergence to $x\log x$
(Carlen 2010, proof of Theorem 2.6, second limit in formula (2.8), with q=p-1)

If $X$ is self-adjoint and its real spectrum is contained in
$(0,\infty)$, then the continuous functional calculus of
$x\mapsto q^{-1}(x^{1+q}-x)$ converges to the continuous functional calculus of
$x\mapsto x\log x$ as $q\downarrow0$.

Proof: On the spectrum of $X$ one has
$q^{-1}(x^{1+q}-x)=x\,q^{-1}(x^q-1)$ for $q>0$.  The continuous functional calculus turns
this product into $X$ times the calculus of $q^{-1}(x^q-1)$.  The latter converges to
$\log X$ by `tendsto_cfcR_rpow_sub_one_log`; continuity of left multiplication and the CFC
product rule identify the limit with the calculus of $x\mapsto x\log x$.

Source: Eric Carlen, "Trace Inequalities and Quantum Entropy: An Introductory Course",
Contemporary Mathematics 529 (2010), 73–140, Theorem 2.6. Correspondence as an auxiliary lemma used
in the proof of this result. -/
private lemma tendsto_cfcR_rpow_one_add_sub_id_scaled_mul_log {X : 𝓐}
    (hX : IsSelfAdjoint X) (Xs : spectrum ℝ X ⊆ Set.Ioi (0 : ℝ)) :
    Filter.Tendsto
      (fun q : ℝ => cfcR (fun x : ℝ ↦ q⁻¹ * (x ^ ((1 : ℝ) + q) - x)) X)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (cfcR (fun x : ℝ ↦ x * Real.log x) X)) := by
  have hlim := tendsto_cfcR_rpow_sub_one_log (𝓐 := 𝓐) (X := X) Xs
  have hscaled_cont (q : ℝ) :
      ContinuousOn (fun x : ℝ ↦ q⁻¹ * (x ^ q - 1)) (spectrum ℝ X) := by
    have hpow : ContinuousOn (fun x : ℝ ↦ x ^ q) (spectrum ℝ X) := by
      intro x hx
      exact (Real.continuousAt_rpow_const x q
        (Or.inl (Set.mem_Ioi.mp (Xs hx)).ne')).continuousWithinAt
    exact continuousOn_const.mul (hpow.sub continuousOn_const)
  have hlog_cont : ContinuousOn (fun x : ℝ ↦ Real.log x) (spectrum ℝ X) :=
    Real.continuousOn_log.mono (by
      intro x hx
      simpa [Set.mem_compl_iff] using (Set.mem_Ioi.mp (Xs hx)).ne')
  have hmul_eq (q : ℝ) (hq : 0 < q) :
      cfcR (fun x : ℝ ↦ q⁻¹ * (x ^ ((1 : ℝ) + q) - x)) X =
        X * cfcR (fun x : ℝ ↦ q⁻¹ * (x ^ q - 1)) X := by
    dsimp [cfcR]
    rw [show cfc (R := ℝ) (A := 𝓐) (p := IsSelfAdjoint)
        (fun x : ℝ ↦ q⁻¹ * (x ^ ((1 : ℝ) + q) - x)) X =
        cfc (R := ℝ) (A := 𝓐) (p := IsSelfAdjoint)
          (fun x : ℝ ↦ x * (q⁻¹ * (x ^ q - 1))) X by
      apply cfc_congr
      intro x hx
      change q⁻¹ * (x ^ ((1 : ℝ) + q) - x) = x * (q⁻¹ * (x ^ q - 1))
      rw [show x ^ ((1 : ℝ) + q) = x * x ^ q by
        simpa [Real.rpow_one] using Real.rpow_add (Set.mem_Ioi.mp (Xs hx)) (1 : ℝ) q]
      ring, cfc_mul (f := fun x : ℝ ↦ x) (g := fun x : ℝ ↦ q⁻¹ * (x ^ q - 1))
        (a := X) (hf := continuousOn_id) (hg := hscaled_cont q),
      cfc_id' (R := ℝ) (a := X) (ha := hX)]
  have htarget :
      X * cfcR (fun x : ℝ ↦ Real.log x) X =
        cfcR (fun x : ℝ ↦ x * Real.log x) X := by
    dsimp [cfcR]
    rw [cfc_mul (f := fun x : ℝ ↦ x) (g := fun x : ℝ ↦ Real.log x) (a := X)
        (hf := continuousOn_id) (hg := hlog_cont),
      cfc_id' (R := ℝ) (a := X) (ha := hX)]
  rw [← htarget]
  refine Filter.Tendsto.congr' ?_ (by
    simpa [ContinuousLinearMap.mul_apply'] using
      ((ContinuousLinearMap.mul ℝ (𝓐) X).continuous.tendsto
        (cfcR (fun x : ℝ ↦ Real.log x) X)).comp hlim)
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact (hmul_eq q (Set.mem_Ioi.mp hq)).symm
end LogLimit
end LownerHeinzCore
end

set_option autoImplicit true
open LownerHeinzCore
universe u
open CFC
variable {𝓐 : Type u}
variable [CStarAlgebra 𝓐] [PartialOrder 𝓐] [StarOrderedRing 𝓐]
variable [Nontrivial 𝓐]
variable [NonnegSpectrumClass ℝ 𝓐]
namespace LownerHeinzCore
theorem _root_.solution :
    OperatorConvexOn (𝓐 := 𝓐) (Set.Ioi (0 : ℝ)) (fun x : ℝ ↦ x * Real.log x) := by
  dsimp [OperatorConvexOn]
  intro A B u hA hB hu0 hu1 As Bs
  set C : 𝓐 := (1 - u) • A + u • B
  have hC : IsSelfAdjoint C := by simpa [C] using isSelfAdjoint_convexCombo u hA hB
  have Cs : spectrum ℝ C ⊆ Set.Ioi (0 : ℝ) := by
    simpa [C] using
      spectrum_convexCombo_Ioi (A := A) (B := B) (t := u) hA hB hu0 hu1 As Bs
  have hlimAB := Filter.Tendsto.add
    (Filter.Tendsto.const_smul
      (tendsto_cfcR_rpow_one_add_sub_id_scaled_mul_log (X := A) hA As) (1 - u))
    (Filter.Tendsto.const_smul
      (tendsto_cfcR_rpow_one_add_sub_id_scaled_mul_log (X := B) hB Bs) u)
  have hmain :
      cfcR (fun x : ℝ ↦ x * Real.log x) C ≤
        (1 - u) • cfcR (fun x : ℝ ↦ x * Real.log x) A +
          u • cfcR (fun x : ℝ ↦ x * Real.log x) B := by
    refine le_of_tendsto_of_tendsto
      (tendsto_cfcR_rpow_one_add_sub_id_scaled_mul_log (X := C) hC Cs) hlimAB ?_
    filter_upwards [nhdsGT_basis 0 |>.mem_of_mem zero_lt_one] with q hq
    have hconv :=
      rpow_one_add_sub_id_scaled_operatorConvexOn_Ioi
        (𝓐 := 𝓐) q ⟨by linarith [hq.1], hq.2⟩ hq.1.ne'
    dsimp [OperatorConvexOn] at hconv
    exact hconv (A := A) (B := B) (t := u) hA hB hu0 hu1 As Bs
  simpa [C] using hmain
end LownerHeinzCore
