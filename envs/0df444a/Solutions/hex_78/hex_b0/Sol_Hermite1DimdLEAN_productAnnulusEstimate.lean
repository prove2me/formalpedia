-- Prove2me | solution 1 for Hermite1DimdLEAN.productAnnulusEstimate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T02:56:00.972577+00:00
-- url     : https://prove2.me/submissions/ec8ead3a-7dc1-4295-a9cf-8497adbc6aba

module
public import Definitions.hex_33.hex_00.Def_LeanPool_PhaseRetrieval_DimdPoly_Internal_Hermite1Dimd_Definitions
public import Definitions.hex_7e.hex_65.Def_LeanPool_PhaseRetrieval_DimdPoly_Internal_Hermite1Dimd_BlockLocalization
public import Definitions.hex_82.hex_58.Def_LeanPool_PhaseRetrieval_DimdPoly_Internal_Hermite1Dimd_DegreeBookkeeping
public import Definitions.hex_85.hex_ef.Def_LeanPool_PhaseRetrieval_DimdPoly_Internal_Hermite1Dimd_ImportedAnalyticInputs
public import Definitions.hex_23.hex_25.Def_LeanPool_PhaseRetrieval_DimdPoly_Internal_Hermite1Dimd_ProductBasisAndAnnuli
public import Mathlib.Tactic.NormNum.Parity
public import Definitions.hex_0f.hex_54.Def_LeanPool_PhaseRetrieval_DimdPoly_Internal_Hermite1Dimd_ProductAnnulusCircle
public import Theorems.hex_a5.hex_74.Thm_Hermite1DimdLEAN_rhoPointwise
public import Theorems.hex_0c.hex_4f.Thm_Hermite1DimdLEAN_annulusIntegrablePolynomial
public import Theorems.hex_eb.hex_78.Thm_Hermite1DimdLEAN_annulusRotationAveraging
public import Theorems.hex_03.hex_36.Thm_Hermite1DimdLEAN_explicitLocalAndFarSupport
public import Theorems.hex_91.hex_02.Thm_Hermite1DimdLEAN_highFrequencyThreshold
public import Theorems.hex_c5.hex_45.Thm_Hermite1DimdLEAN_localDegreeInterval
public import Theorems.hex_9c.hex_d8.Thm_Hermite1DimdLEAN_productBasisPhaseLaw
public import Theorems.hex_aa.hex_52.Thm_Hermite1DimdLEAN_scaledHighFrequencyBandEstimate
public import Theorems.hex_a8.hex_87.Thm_Hermite1DimdLEAN_scaledPositiveFrequencyCircleEstimate
public import Theorems.hex_6d.hex_cf.Thm_Hermite1DimdLEAN_uniformLowAnnulusWidthBound
public import Theorems.hex_05.hex_7f.Thm_Hermite1DimdLEAN_zeroFrequencyAbsent
public import Theorems.hex_1d.hex_8e.Thm_Hermite1DimdLEAN_zeroPaddingBand
public import Theorems.hex_eb.hex_ca.Thm_HermitekLEAN_hermiteCoeff_phi0
public import Theorems.hex_2d.hex_6f.Thm_HermitekLEAN_qkn_real
attribute [local simp] HermitekLEAN.hermiteCoeff_phi0
attribute [local simp] HermitekLEAN.qkn_real


section
@[expose] public section
open Complex MeasureTheory Real Finset
open scoped BigOperators ComplexConjugate
noncomputable section
namespace Hermite1DimdLEAN
private theorem localPart_support_image_totalDegree
    {d : ℕ} (j : MultiIndex d) (M : ℕ) (G : FiniteHermiteSum d) :
    (localPart j M G).support.image totalDegree = localDegreeSet j M G := by
  rcases explicitLocalAndFarSupport (j := j) (M := M) (G := G) with
    ⟨_, _, hsupport, _⟩
  rw [hsupport]
  rfl
private theorem localDegreeSet_pos
    {d : ℕ} (κ : MultiIndex d) (j : MultiIndex d) (M : ℕ) (G : FiniteHermiteSum d)
    (horth : hermiteInnerNu κ G = 0) :
    ∀ n ∈ localDegreeSet j M G, 0 < n := by
  intro n hn
  have hzero : 0 ∉ localDegreeSet j M G := zeroFrequencyAbsent κ j M G horth
  exact Nat.pos_of_ne_zero (by
    intro hn0
    exact hzero (hn0 ▸ hn))
private theorem localDegreeSet_card_le_degreeWidth
    {d : ℕ} (j : MultiIndex d) (M : ℕ) (G : FiniteHermiteSum d) :
    (localDegreeSet j M G).card ≤ degreeWidth j M :=
  (localDegreeInterval j M G).2
private lemma fourier_mk_eq_exp
    (n : ℤ) (θ : ℝ) :
    (fourier n (QuotientAddGroup.mk θ : Circle) : ℂ) =
      Complex.exp (Complex.I * (n : ℂ) * θ) := by
  rw [fourier_coe_apply]
  congr 1
  simp only [T, HermiteLEAN.T]
  push_cast
  field_simp
private theorem productBasisPhaseLawCircle
    {d : ℕ} (κ α : MultiIndex d) (t : Circle) (z : CSpace d) :
    PhiKappaAlpha κ α (fun q => (fourier (1 : ℤ) t : ℂ) * z q) =
      (fourier (((totalDegree α : ℤ) - (totalDegree κ : ℤ)) : ℤ) t : ℂ) *
        PhiKappaAlpha κ α z := by
  induction t using Quotient.inductionOn with
  | h θ =>
    have hrot :
        (fun q => (fourier (1 : ℤ) (QuotientAddGroup.mk θ : Circle) : ℂ) * z q) =
          fun q => Complex.exp (Complex.I * θ) * z q := by
      funext q
      rw [fourier_mk_eq_exp]
      simp_all
    rw [hrot, productBasisPhaseLaw, fourier_mk_eq_exp]
    apply congrArg₂ (· * ·)
    · congr 1
      push_cast
      ring
    · rfl
private theorem localOrbit_eq_positiveFrequencyPolynomial
    {d : ℕ} (κ : MultiIndex d) (j : MultiIndex d) (M : ℕ) (G : FiniteHermiteSum d)
    (z : CSpace d) :
    (fun t : Circle =>
      (fourier (totalDegree κ : ℤ) t : ℂ) *
        evalHermiteSum κ (localPart j M G)
          (fun q => (fourier (1 : ℤ) t : ℂ) * z q)) =
      positiveFrequencyPolynomial (localDegreeSet j M G) (orbitCoeff κ j M G z) := by
  funext t
  classical
  let s : Finset (MultiIndex d) := (localPart j M G).support
  have hs : s.image totalDegree = localDegreeSet j M G := by
    simp [s, localPart_support_image_totalDegree (j := j) (M := M) (G := G)]
  have hgroup :=
    Finset.sum_image' (s := s) (g := totalDegree)
      (f := fun n : ℕ => orbitCoeff κ j M G z n * fourier (n : ℤ) t)
      (h := fun α : MultiIndex d =>
        ((localPart j M G).coeff α * PhiKappaAlpha κ α z) * fourier (totalDegree α : ℤ) t)
      (eq := by
        intro α hα
        unfold orbitCoeff
        change
          (∑ β ∈ (localPart j M G).support.filter (fun β => totalDegree β = totalDegree α),
              (localPart j M G).coeff β * PhiKappaAlpha κ β z) *
            fourier (totalDegree α : ℤ) t =
            ∑ j_1 ∈ s with totalDegree j_1 = totalDegree α,
              ((localPart j M G).coeff j_1 * PhiKappaAlpha κ j_1 z) *
                fourier (totalDegree j_1 : ℤ) t
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl ?_
        simp_all)
  calc
    (fourier (totalDegree κ : ℤ) t : ℂ) *
        evalHermiteSum κ (localPart j M G) (fun q => (fourier (1 : ℤ) t : ℂ) * z q)
      = ∑ α ∈ s,
          ((localPart j M G).coeff α * PhiKappaAlpha κ α z) * fourier (totalDegree α : ℤ) t := by
            unfold evalHermiteSum
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl ?_
            intro α hα
            rw [productBasisPhaseLawCircle]
            have hadd :
                ((totalDegree κ : ℤ) + ((totalDegree α : ℤ) - (totalDegree κ : ℤ))) =
                  (totalDegree α : ℤ) := by omega
            calc
              (fourier (totalDegree κ : ℤ) t : ℂ) *
                  ((localPart j M G).coeff α *
                    ((fourier (((totalDegree α : ℤ) - (totalDegree κ : ℤ)) : ℤ) t : ℂ) *
                      PhiKappaAlpha κ α z))
                  = ((localPart j M G).coeff α * PhiKappaAlpha κ α z) *
                      ((fourier (totalDegree κ : ℤ) t : ℂ) *
                        (fourier (((totalDegree α : ℤ) - (totalDegree κ : ℤ)) : ℤ) t : ℂ)) := by
                          ring
              _ = ((localPart j M G).coeff α * PhiKappaAlpha κ α z) *
                    (fourier (totalDegree α : ℤ) t : ℂ) := by
                      rw [← fourier_add]
                      simp [hadd]
    _ = ∑ n ∈ s.image totalDegree, orbitCoeff κ j M G z n * fourier (n : ℤ) t := by
          exact hgroup.symm
    _ = ∑ n ∈ localDegreeSet j M G, orbitCoeff κ j M G z n * fourier (n : ℤ) t := by rw [hs]
    _ = positiveFrequencyPolynomial (localDegreeSet j M G) (orbitCoeff κ j M G z) t := by
          simp [positiveFrequencyPolynomial]
private theorem localOrbit_hasPositiveFrequencySupport
    {d : ℕ} (κ : MultiIndex d) (j : MultiIndex d) (M : ℕ) (G : FiniteHermiteSum d)
    (z : CSpace d) :
    HasPositiveFrequencySupport
      (fun t : Circle =>
        (fourier (totalDegree κ : ℤ) t : ℂ) *
          evalHermiteSum κ (localPart j M G)
            (fun q => (fourier (1 : ℤ) t : ℂ) * z q))
      (localDegreeSet j M G) :=
  ⟨orbitCoeff κ j M G z, localOrbit_eq_positiveFrequencyPolynomial (κ := κ)
    (j := j) (M := M) (G := G) z⟩
private theorem localOrbit_hasBandlimitedSupport
    {d : ℕ} (κ : MultiIndex d) (j : MultiIndex d) (M : ℕ) (G : FiniteHermiteSum d)
    (z : CSpace d) :
    HasBandlimitedSupport
      (fun t : Circle =>
        (fourier (totalDegree κ : ℤ) t : ℂ) *
          evalHermiteSum κ (localPart j M G)
            (fun q => (fourier (1 : ℤ) t : ℂ) * z q))
      (degreeIntervalLower j M) (degreeWidth j M) := by
  obtain ⟨c, hc⟩ := zeroPaddingBand
    (N := degreeIntervalLower j M) (L := degreeWidth j M)
    (E := localDegreeSet j M G) (b := orbitCoeff κ j M G z)
    (hE := by
      intro n hn
      rcases (localDegreeInterval j M G).1 n hn with ⟨hlo, hhi⟩
      constructor
      · exact hlo
      · dsimp [degreeWidth]
        omega)
  refine ⟨c, ?_⟩
  rw [localOrbit_eq_positiveFrequencyPolynomial (κ := κ) (j := j) (M := M) (G := G) z]
  exact hc
private lemma measurableSet_productAnnulus
    {d : ℕ} (j : MultiIndex d) :
    MeasurableSet (productAnnulus j) := by
  classical
  have h :
      MeasurableSet (⋂ q : Fin d, {z : CSpace d | (j q : ℝ) ≤ ‖z q‖ ∧ ‖z q‖ < (j q : ℝ) + 1}) := by
    refine MeasurableSet.iInter (f := fun q : Fin d =>
      {z : CSpace d | (j q : ℝ) ≤ ‖z q‖ ∧ ‖z q‖ < (j q : ℝ) + 1}) ?_
    intro q
    have hge : MeasurableSet {z : CSpace d | (j q : ℝ) ≤ ‖z q‖} :=
      measurableSet_le measurable_const (measurable_norm.comp (continuous_apply q).measurable)
    have hlt : MeasurableSet {z : CSpace d | ‖z q‖ < (j q : ℝ) + 1} :=
      measurableSet_lt (measurable_norm.comp (continuous_apply q).measurable) measurable_const
    simpa [Set.ofPred_and] using hge.inter hlt
  simpa [productAnnulus, Set.ofPred_forall] using h
private lemma continuous_PhiKappaAlpha
    {d : ℕ} (κ α : MultiIndex d) :
    Continuous (PhiKappaAlpha κ α) := by
  unfold PhiKappaAlpha oneDimPhi
  continuity
private lemma continuous_evalHermiteSum
    {d : ℕ} (κ : MultiIndex d) (G : FiniteHermiteSum d) :
    Continuous (evalHermiteSum κ G) := by
  unfold evalHermiteSum
  refine continuous_finsetSum _ ?_
  intro α hα
  exact continuous_const.mul (continuous_PhiKappaAlpha (κ := κ) (α := α))
private lemma continuous_nuKappa
    {d : ℕ} (κ : MultiIndex d) :
    Continuous (nuKappa κ) := by
  exact continuous_PhiKappaAlpha (κ := κ) (α := (0 : MultiIndex d))
private lemma continuous_rho_localPart_sq
    {d : ℕ} (κ : MultiIndex d) (j : MultiIndex d) (M : ℕ) (G : FiniteHermiteSum d) :
    Continuous (fun z : CSpace d =>
      rho (nuKappa κ z) (evalHermiteSum κ (localPart j M G) z) ^ 2) := by
  unfold rho
  exact ((continuous_nuKappa (κ := κ)).add (continuous_evalHermiteSum (κ := κ)
    (localPart j M G))).norm.sub (continuous_nuKappa (κ := κ)).norm |>.abs.pow 2
private lemma rho_unit_mul (u a b : ℂ) (hu : ‖u‖ = 1) :
    rho (u * a) (u * b) = rho a b := by
  have hsum : u * a + u * b = u * (a + b) := by ring
  have h1 : ‖u * (a + b)‖ = ‖a + b‖ := by rw [norm_mul, hu, one_mul]
  have h2 : ‖u * a‖ = ‖a‖ := by rw [norm_mul, hu, one_mul]
  unfold rho
  rw [hsum, h1, h2]
private lemma localOrbit_norm_sq
    {d : ℕ} (κ : MultiIndex d) (j : MultiIndex d) (M : ℕ)
    (G : FiniteHermiteSum d) (z : CSpace d) (t : Circle) :
    ‖evalHermiteSum κ (localPart j M G)
        (fun q => (fourier (1 : ℤ) t : ℂ) * z q)‖ ^ 2 =
      ‖localOrbit κ j M G z t‖ ^ 2 := by
  unfold localOrbit
  rw [norm_mul, show ‖(fourier (totalDegree κ : ℤ) t : ℂ)‖ = 1 by
    simp [fourier_apply, Circle.norm_coe], one_mul]
private lemma localOrbit_defect_sq
    {d : ℕ} (κ : MultiIndex d) (j : MultiIndex d) (M : ℕ)
    (G : FiniteHermiteSum d) (z : CSpace d) (t : Circle) :
    rho (nuKappa κ (fun q => (fourier (1 : ℤ) t : ℂ) * z q))
      (evalHermiteSum κ (localPart j M G)
        (fun q => (fourier (1 : ℤ) t : ℂ) * z q)) ^ 2 =
      rho (nuKappa κ z) (localOrbit κ j M G z t) ^ 2 := by
  have h0 : totalDegree (0 : MultiIndex d) = 0 := by simp [totalDegree]
  have hphase :=
    productBasisPhaseLawCircle (κ := κ) (α := (0 : MultiIndex d)) t z
  have hphase' :
      nuKappa κ (fun q => (fourier (1 : ℤ) t : ℂ) * z q) =
        (fourier (-(totalDegree κ : ℤ)) t : ℂ) * nuKappa κ z := by simpa [nuKappa, h0] using hphase
  have hu : ‖(fourier (totalDegree κ : ℤ) t : ℂ)‖ = 1 := by
    simp [fourier_apply, Circle.norm_coe]
  have hphaseρ :=
    rho_unit_mul
      (u := (fourier (totalDegree κ : ℤ) t : ℂ))
      (a := nuKappa κ (fun q => (fourier (1 : ℤ) t : ℂ) * z q))
      (b := evalHermiteSum κ (localPart j M G)
        (fun q => (fourier (1 : ℤ) t : ℂ) * z q))
      hu
  have hmain :
      rho (nuKappa κ (fun q => (fourier (1 : ℤ) t : ℂ) * z q))
        (evalHermiteSum κ (localPart j M G)
          (fun q => (fourier (1 : ℤ) t : ℂ) * z q)) =
      rho (nuKappa κ z) (localOrbit κ j M G z t) := by
    calc
      rho (nuKappa κ (fun q => (fourier (1 : ℤ) t : ℂ) * z q))
          (evalHermiteSum κ (localPart j M G)
            (fun q => (fourier (1 : ℤ) t : ℂ) * z q))
        = rho
            ((fourier (totalDegree κ : ℤ) t : ℂ) *
              nuKappa κ (fun q => (fourier (1 : ℤ) t : ℂ) * z q))
            ((fourier (totalDegree κ : ℤ) t : ℂ) *
              evalHermiteSum κ (localPart j M G)
                (fun q => (fourier (1 : ℤ) t : ℂ) * z q)) := by simpa using hphaseρ.symm
      _ = rho (nuKappa κ z) (localOrbit κ j M G z t) := by
            rw [hphase']
            have hcancel :
                (fourier (totalDegree κ : ℤ) t : ℂ) *
                    (fourier (-(totalDegree κ : ℤ)) t : ℂ) = 1 := by
              rw [← fourier_add]
              simp
            rw [localOrbit, ← mul_assoc, hcancel, one_mul]
  exact congrArg (fun x : ℝ => x ^ 2) hmain
private lemma integrable_localOrbit_mass
    {d : ℕ} (κ : MultiIndex d) (j : MultiIndex d) (M : ℕ)
    (G : FiniteHermiteSum d) (z : CSpace d) :
    Integrable (fun t : Circle => ‖localOrbit κ j M G z t‖ ^ 2) AddCircle.haarAddCircle := by
  have hrot : Continuous (fun t : Circle => fun q : Fin d =>
      (fourier (1 : ℤ) t : ℂ) * z q) := by continuity
  have hcont : Continuous (fun t : Circle => ‖localOrbit κ j M G z t‖ ^ 2) := by
    unfold localOrbit
    refine (((fourier (totalDegree κ : ℤ)).continuous.mul
      ((continuous_evalHermiteSum (κ := κ) (localPart j M G)).comp hrot)).norm.pow 2).congr ?_
    intro t
    rfl
  simpa [MeasureTheory.integrableOn_univ] using
    (hcont.continuousOn.integrableOn_compact isCompact_univ :
      IntegrableOn (fun t : Circle => ‖localOrbit κ j M G z t‖ ^ 2) Set.univ
          AddCircle.haarAddCircle)
private lemma integrable_localOrbit_defect
    {d : ℕ} (κ : MultiIndex d) (j : MultiIndex d) (M : ℕ)
    (G : FiniteHermiteSum d) (z : CSpace d) :
    Integrable (fun t : Circle => rho (nuKappa κ z) (localOrbit κ j M G z t) ^ 2)
      AddCircle.haarAddCircle := by
  have hrot : Continuous (fun t : Circle => fun q : Fin d =>
      (fourier (1 : ℤ) t : ℂ) * z q) := by continuity
  have hloc : Continuous (fun t : Circle => localOrbit κ j M G z t) := by
    unfold localOrbit
    exact ((fourier (totalDegree κ : ℤ)).continuous.mul
      ((continuous_evalHermiteSum (κ := κ) (localPart j M G)).comp hrot))
  have hcont : Continuous (fun t : Circle => rho (nuKappa κ z) (localOrbit κ j M G z t) ^ 2) := by
    have hnu : Continuous (fun _ : Circle => nuKappa κ z) := continuous_const
    refine (((hnu.add hloc).norm.sub hnu.norm).abs.pow 2).congr ?_
    intro t
    rfl
  simpa [MeasureTheory.integrableOn_univ] using
    (hcont.continuousOn.integrableOn_compact isCompact_univ :
      IntegrableOn (fun t : Circle => rho (nuKappa κ z) (localOrbit κ j M G z t) ^ 2)
        Set.univ AddCircle.haarAddCircle)
private lemma localOrbit_mass_lintegral
    {d : ℕ} (κ : MultiIndex d) (j : MultiIndex d) (M : ℕ)
    (G : FiniteHermiteSum d) (z : CSpace d) :
    ∫⁻ t : Circle,
        ENNReal.ofReal
          (‖evalHermiteSum κ (localPart j M G)
            (fun q => (fourier (1 : ℤ) t : ℂ) * z q)‖ ^ 2)
      ∂ AddCircle.haarAddCircle =
      ENNReal.ofReal (circleL2NormSq (localOrbit κ j M G z)) := by
  calc
    ∫⁻ t : Circle,
        ENNReal.ofReal
          (‖evalHermiteSum κ (localPart j M G)
            (fun q => (fourier (1 : ℤ) t : ℂ) * z q)‖ ^ 2)
      ∂ AddCircle.haarAddCircle
      = ∫⁻ t : Circle, ENNReal.ofReal (‖localOrbit κ j M G z t‖ ^ 2)
          ∂ AddCircle.haarAddCircle := by
            refine lintegral_congr_ae ?_
            filter_upwards with t
            exact congrArg ENNReal.ofReal
              (localOrbit_norm_sq (κ := κ) (j := j) (M := M) (G := G) z t)
    _ = ENNReal.ofReal (circleL2NormSq (localOrbit κ j M G z)) := by
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
        (integrable_localOrbit_mass (κ := κ) (j := j) (M := M) (G := G) z)
        (ae_of_all _ (by intro t; positivity))]
      simp [circleL2NormSq]
private lemma localOrbit_defect_lintegral
    {d : ℕ} (κ : MultiIndex d) (j : MultiIndex d) (M : ℕ)
    (G : FiniteHermiteSum d) (z : CSpace d) :
    ∫⁻ t : Circle,
        ENNReal.ofReal
          (rho (nuKappa κ (fun q => (fourier (1 : ℤ) t : ℂ) * z q))
            (evalHermiteSum κ (localPart j M G)
              (fun q => (fourier (1 : ℤ) t : ℂ) * z q)) ^ 2)
      ∂ AddCircle.haarAddCircle =
      ENNReal.ofReal
        (circleL2NormSq (fun t : Circle => rho (nuKappa κ z) (localOrbit κ j M G z t))) := by
  calc
    ∫⁻ t : Circle,
        ENNReal.ofReal
          (rho (nuKappa κ (fun q => (fourier (1 : ℤ) t : ℂ) * z q))
            (evalHermiteSum κ (localPart j M G)
              (fun q => (fourier (1 : ℤ) t : ℂ) * z q)) ^ 2)
      ∂ AddCircle.haarAddCircle
      = ∫⁻ t : Circle,
          ENNReal.ofReal (rho (nuKappa κ z) (localOrbit κ j M G z t) ^ 2)
        ∂ AddCircle.haarAddCircle := by
          refine lintegral_congr_ae ?_
          filter_upwards with t
          exact congrArg ENNReal.ofReal
            (localOrbit_defect_sq (κ := κ) (j := j) (M := M) (G := G) z t)
    _ = ENNReal.ofReal
        (circleL2NormSq (fun t : Circle => rho (nuKappa κ z) (localOrbit κ j M G z t))) := by
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
        (integrable_localOrbit_defect (κ := κ) (j := j) (M := M) (G := G) z)
        (ae_of_all _ (by intro t; positivity))]
      simp [circleL2NormSq]
private lemma indicator_mass_integrable
    {d : ℕ} (κ : MultiIndex d) (j : MultiIndex d) (M : ℕ) (G : FiniteHermiteSum d) :
    Integrable
      ((productAnnulus j).indicator
        (fun z : CSpace d => ‖evalHermiteSum κ (localPart j M G) z‖ ^ 2))
      (gaussianMeasure d) := by
  classical
  have hmass_fun_eq :
      (fun z : CSpace d => ‖indicatorMul (productAnnulus j)
          (fun w => evalHermiteSum κ (localPart j M G) w *
            conj (evalHermiteSum κ (localPart j M G) w)) z‖) =
      (productAnnulus j).indicator
        (fun z => ‖evalHermiteSum κ (localPart j M G) z‖ ^ 2) := by
    funext z
    by_cases hz : z ∈ productAnnulus j
    · have hnorm :
        |Complex.normSq (evalHermiteSum κ (localPart j M G) z)| =
          ‖evalHermiteSum κ (localPart j M G) z‖ ^ 2 := by
        have hnonneg : 0 ≤ Complex.normSq (evalHermiteSum κ (localPart j M G) z) := by
          dsimp [Complex.normSq]
          nlinarith only [sq_nonneg (evalHermiteSum κ (localPart j M G) z).re,
            sq_nonneg (evalHermiteSum κ (localPart j M G) z).im]
        rw [abs_of_nonneg hnonneg, Complex.sq_norm]
      simp [indicatorMul, Set.indicator, hz, Complex.mul_conj']
    · simp [indicatorMul, Set.indicator, hz]
  rw [← hmass_fun_eq]
  exact
    ((annulusIntegrablePolynomial (j := j) (κ := κ)
      (G := localPart j M G) (H := localPart j M G)).norm)
private lemma annulusMass_localOrbit_lintegral
    {d : ℕ} (κ : MultiIndex d) (j : MultiIndex d) (M : ℕ)
    (G : FiniteHermiteSum d) :
    ENNReal.ofReal (annulusMass j (evalHermiteSum κ (localPart j M G))) =
      ∫⁻ z : CSpace d,
        Set.indicator (productAnnulus j)
          (fun z => ENNReal.ofReal (circleL2NormSq (localOrbit κ j M G z))) z
      ∂ gaussianMeasure d := by
  classical
  have hmass_int := indicator_mass_integrable (κ := κ) (j := j) (M := M) (G := G)
  have hmass0 :
      ENNReal.ofReal (annulusMass j (evalHermiteSum κ (localPart j M G))) =
        ∫⁻ z : CSpace d,
          ENNReal.ofReal
            ((productAnnulus j).indicator
              (fun z => ‖evalHermiteSum κ (localPart j M G) z‖ ^ 2) z)
        ∂ gaussianMeasure d := by
    simpa [annulusMass, Set.indicator] using
      (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hmass_int
        (ae_of_all _ (by
          intro z
          by_cases hz : z ∈ productAnnulus j <;> simp [hz])))
  have hFmass :
      Measurable (fun z : CSpace d => ENNReal.ofReal (‖evalHermiteSum κ (localPart j M G) z‖ ^ 2))
          := by
    have hcont : Continuous (evalHermiteSum κ (localPart j M G)) :=
      continuous_evalHermiteSum (κ := κ) (localPart j M G)
    exact (ENNReal.measurable_ofReal.comp (hcont.norm.pow 2).measurable)
  have havg :=
    annulusRotationAveraging (j := j)
      (F := fun z : CSpace d => ENNReal.ofReal (‖evalHermiteSum κ (localPart j M G) z‖ ^ 2))
      hFmass
  have hmass_indicator :
      ∫⁻ z : CSpace d,
          ENNReal.ofReal
            ((productAnnulus j).indicator
              (fun z => ‖evalHermiteSum κ (localPart j M G) z‖ ^ 2) z)
        ∂ gaussianMeasure d
        =
      ∫⁻ z : CSpace d,
          if z ∈ productAnnulus j then
            ENNReal.ofReal (‖evalHermiteSum κ (localPart j M G) z‖ ^ 2)
          else 0
        ∂ gaussianMeasure d := by
    refine lintegral_congr_ae ?_
    filter_upwards with z
    by_cases hz : z ∈ productAnnulus j <;> simp [Set.indicator, hz]
  calc
    ENNReal.ofReal (annulusMass j (evalHermiteSum κ (localPart j M G)))
      = ∫⁻ z : CSpace d,
          if z ∈ productAnnulus j then
            ∫⁻ t : Circle,
              ENNReal.ofReal
                (‖evalHermiteSum κ (localPart j M G)
                  (fun q => (fourier (1 : ℤ) t : ℂ) * z q)‖ ^ 2)
            ∂ AddCircle.haarAddCircle
          else 0
        ∂ gaussianMeasure d := by
          simp_all
    _ = ∫⁻ z : CSpace d,
          Set.indicator (productAnnulus j)
            (fun z => ENNReal.ofReal (circleL2NormSq (localOrbit κ j M G z))) z
        ∂ gaussianMeasure d := by
          refine lintegral_congr_ae ?_
          filter_upwards with z
          by_cases hz : z ∈ productAnnulus j
          · simpa [Set.indicator, hz]
              using (localOrbit_mass_lintegral (κ := κ) (j := j) (M := M) (G := G) z)
          · simp [Set.indicator, hz]
private lemma defectAnnulusMass_localOrbit_lintegral
    {d : ℕ} (κ : MultiIndex d) (j : MultiIndex d) (M : ℕ)
    (G : FiniteHermiteSum d) :
    ENNReal.ofReal (defectAnnulusMass κ j (evalHermiteSum κ (localPart j M G))) =
      ∫⁻ z : CSpace d,
        Set.indicator (productAnnulus j)
          (fun z =>
            ENNReal.ofReal
              (circleL2NormSq (fun t : Circle => rho (nuKappa κ z) (localOrbit κ j M G z t)))) z
      ∂ gaussianMeasure d := by
  classical
  have hmass_int := indicator_mass_integrable (κ := κ) (j := j) (M := M) (G := G)
  have hrho_cont := continuous_rho_localPart_sq (κ := κ) (j := j) (M := M) (G := G)
  have hdef_meas :
      AEStronglyMeasurable
        ((productAnnulus j).indicator
          (fun z : CSpace d => rho (nuKappa κ z) (evalHermiteSum κ (localPart j M G) z) ^ 2))
        (gaussianMeasure d) := by
    simpa [Set.indicator] using
      (hrho_cont.measurable.indicator (measurableSet_productAnnulus (j := j))).aestronglyMeasurable
  have hdef_le_mass :
      ∀ᵐ z ∂ gaussianMeasure d,
        ‖(productAnnulus j).indicator
            (fun z : CSpace d => rho (nuKappa κ z) (evalHermiteSum κ (localPart j M G) z) ^ 2) z‖ ≤
          ‖(productAnnulus j).indicator
            (fun z : CSpace d => ‖evalHermiteSum κ (localPart j M G) z‖ ^ 2) z‖ := by
    filter_upwards with z
    by_cases hz : z ∈ productAnnulus j
    · have hrho_le :
          rho (nuKappa κ z) (evalHermiteSum κ (localPart j M G) z) ≤
            ‖evalHermiteSum κ (localPart j M G) z‖ := by
        simpa [rho] using
          (rhoPointwise (nuKappa κ z) (evalHermiteSum κ (localPart j M G) z) 0)
      have hsq :
          rho (nuKappa κ z) (evalHermiteSum κ (localPart j M G) z) ^ 2 ≤
            ‖evalHermiteSum κ (localPart j M G) z‖ ^ 2 := sq_le_sq'
          (by
            have hnonneg : 0 ≤ rho (nuKappa κ z) (evalHermiteSum κ (localPart j M G) z) :=
              abs_nonneg _
            linarith only [hrho_le, hnonneg])
          hrho_le
      simp [Set.indicator, hz, hsq]
    · simp [Set.indicator, hz]
  have hdef_int :=
    hmass_int.mono hdef_meas hdef_le_mass
  have hdef0 :
      ENNReal.ofReal (defectAnnulusMass κ j (evalHermiteSum κ (localPart j M G))) =
        ∫⁻ z : CSpace d,
          ENNReal.ofReal
            ((productAnnulus j).indicator
              (fun z => rho (nuKappa κ z) (evalHermiteSum κ (localPart j M G) z) ^ 2) z)
        ∂ gaussianMeasure d := by
    simpa [defectAnnulusMass, Set.indicator] using
      (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hdef_int
        (ae_of_all _ (by
          intro z
          by_cases hz : z ∈ productAnnulus j
          · simp [hz, sq_nonneg (rho (nuKappa κ z) (evalHermiteSum κ (localPart j M G) z))]
          · simp [hz])))
  have hFdef :
      Measurable (fun z : CSpace d => ENNReal.ofReal
        (rho (nuKappa κ z) (evalHermiteSum κ (localPart j M G) z) ^ 2)) :=
    ENNReal.measurable_ofReal.comp hrho_cont.measurable
  have havg :=
    annulusRotationAveraging (j := j)
      (F := fun z : CSpace d => ENNReal.ofReal
        (rho (nuKappa κ z) (evalHermiteSum κ (localPart j M G) z) ^ 2))
      hFdef
  have hdef_indicator :
      ∫⁻ z : CSpace d,
          ENNReal.ofReal
            ((productAnnulus j).indicator
              (fun z => rho (nuKappa κ z) (evalHermiteSum κ (localPart j M G) z) ^ 2) z)
        ∂ gaussianMeasure d
        =
      ∫⁻ z : CSpace d,
          if z ∈ productAnnulus j then
            ENNReal.ofReal (rho (nuKappa κ z) (evalHermiteSum κ (localPart j M G) z) ^ 2)
          else 0
        ∂ gaussianMeasure d := by
    refine lintegral_congr_ae ?_
    filter_upwards with z
    by_cases hz : z ∈ productAnnulus j <;> simp [Set.indicator, hz]
  calc
    ENNReal.ofReal (defectAnnulusMass κ j (evalHermiteSum κ (localPart j M G)))
      = ∫⁻ z : CSpace d,
          if z ∈ productAnnulus j then
            ∫⁻ t : Circle,
              ENNReal.ofReal
                (rho (nuKappa κ (fun q => (fourier (1 : ℤ) t : ℂ) * z q))
                  (evalHermiteSum κ (localPart j M G)
                    (fun q => (fourier (1 : ℤ) t : ℂ) * z q)) ^ 2)
            ∂ AddCircle.haarAddCircle
          else 0
        ∂ gaussianMeasure d := by
          simp_all
    _ = ∫⁻ z : CSpace d,
          Set.indicator (productAnnulus j)
            (fun z =>
              ENNReal.ofReal
                (circleL2NormSq (fun t : Circle => rho (nuKappa κ z) (localOrbit κ j M G z t)))) z
        ∂ gaussianMeasure d := by
          refine lintegral_congr_ae ?_
          filter_upwards with z
          by_cases hz : z ∈ productAnnulus j
          · simpa [Set.indicator, hz]
              using (localOrbit_defect_lintegral (κ := κ) (j := j) (M := M) (G := G) z)
          · simp [Set.indicator, hz]
private lemma productAnnulusConstantSq_nonneg
    (d M : ℕ) :
    0 ≤ productAnnulusConstantSq d M := by
  unfold productAnnulusConstantSq
  positivity
private lemma lowAnnulus_productAnnulusConstant_bound
    {d : ℕ} (hd : 1 ≤ d) (j : MultiIndex d) (M : ℕ)
    (hj : annulusRadius j < degreeThreshold d M) :
    144 * (degreeWidth j M : ℝ) ≤ productAnnulusConstantSq d M := by
  have hwidth :=
    uniformLowAnnulusWidthBound (hd := hd) (j := j) (M := M) hj
  have hwidthR :
      ((degreeWidth j M : ℕ) : ℝ) ≤ (d * (degreeThreshold d M + M) ^ 2 : ℕ) := by
    exact_mod_cast hwidth
  calc
    144 * (degreeWidth j M : ℝ)
      ≤ 144 * ((d * (degreeThreshold d M + M) ^ 2 : ℕ) : ℝ) := by gcongr
    _ = 144 * (d : ℝ) * (((degreeThreshold d M + M : ℕ) : ℝ) ^ 2) := by
          norm_num
          ring
    _ = productAnnulusConstantSq d M := by
          unfold productAnnulusConstantSq
          ring
private lemma highAnnulus_productAnnulusConstant_bound
    {d : ℕ} (hd : 1 ≤ d) (M : ℕ) :
    32 ≤ productAnnulusConstantSq d M := by
  have hd_pos : 0 < d := Nat.succ_le_iff.mp hd
  have hodd_pos : 0 < 2 * M + 1 := by omega
  have hprod_pos : 0 < 120 * d * (2 * M + 1) :=
    Nat.mul_pos (Nat.mul_pos (by decide) hd_pos) hodd_pos
  have hprod_le : 1 ≤ 120 * d * (2 * M + 1) := Nat.succ_le_iff.mpr hprod_pos
  have hdeg_nat : 1 ≤ degreeThreshold d M + M := by
    unfold degreeThreshold
    omega
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdegR : (1 : ℝ) ≤ ((degreeThreshold d M + M : ℕ) : ℝ) := by exact_mod_cast hdeg_nat
  have hsquareR : (1 : ℝ) ≤ (((degreeThreshold d M + M : ℕ) : ℝ) ^ 2) := by nlinarith only [hdegR]
  calc
    32 ≤ 144 * (1 : ℝ) * (1 : ℝ) := by norm_num
    _ ≤ 144 * (d : ℝ) * (((degreeThreshold d M + M : ℕ) : ℝ) ^ 2) := by
      nlinarith only [
        hdR, hsquareR
      ]
    _ = productAnnulusConstantSq d M := by
      unfold productAnnulusConstantSq
      ring
private lemma localOrbit_pointwise_estimate
    {d : ℕ} (hd : 1 ≤ d) (κ : MultiIndex d) (M : ℕ) (j : MultiIndex d)
    (G : FiniteHermiteSum d) (horth : hermiteInnerNu κ G = 0)
    (z : CSpace d) :
    circleL2NormSq (localOrbit κ j M G z) ≤
      productAnnulusConstantSq d M *
        circleL2NormSq (fun t : Circle => rho (nuKappa κ z) (localOrbit κ j M G z t)) := by
  by_cases hlow : annulusRadius j < degreeThreshold d M
  · have hbase :=
      scaledPositiveFrequencyCircleEstimate (a := nuKappa κ z)
        (E := localDegreeSet j M G)
        (P := localOrbit κ j M G z)
        (localDegreeSet_pos (κ := κ) (j := j) (M := M) (G := G) horth)
        (localOrbit_hasPositiveFrequencySupport (κ := κ) (j := j) (M := M) (G := G) z)
    have hcard :
        144 * ((localDegreeSet j M G).card : ℝ) ≤ productAnnulusConstantSq d M := by
      have hcard_le : ((localDegreeSet j M G).card : ℝ) ≤ degreeWidth j M := by
        exact_mod_cast localDegreeSet_card_le_degreeWidth (j := j) (M := M) (G := G)
      have hconst := lowAnnulus_productAnnulusConstant_bound (hd := hd) (j := j) (M := M) hlow
      linarith only [hcard_le, hconst]
    have hnonneg :
        0 ≤ circleL2NormSq (fun t : Circle => rho (nuKappa κ z) (localOrbit κ j M G z t)) := by
      unfold circleL2NormSq
      exact integral_nonneg fun t => sq_nonneg _
    calc
      circleL2NormSq (localOrbit κ j M G z)
        ≤ 144 * ((localDegreeSet j M G).card : ℝ) *
            circleL2NormSq (fun t : Circle => rho (nuKappa κ z) (localOrbit κ j M G z t)) := by
              exact hbase
      _ ≤ productAnnulusConstantSq d M *
            circleL2NormSq (fun t : Circle => rho (nuKappa κ z) (localOrbit κ j M G z t)) := by
              gcongr
  · have hhigh : degreeThreshold d M ≤ annulusRadius j := Nat.le_of_not_lt hlow
    have hgap := highFrequencyThreshold (hd := hd) (j := j) (M := M) hhigh
    have hbase :=
      scaledHighFrequencyBandEstimate (a := nuKappa κ z)
        (N := degreeIntervalLower j M) (L := degreeWidth j M)
        (P := localOrbit κ j M G z) hgap
        (localOrbit_hasBandlimitedSupport (κ := κ) (j := j) (M := M) (G := G) z)
    have hconst : 32 ≤ productAnnulusConstantSq d M :=
      highAnnulus_productAnnulusConstant_bound (hd := hd) (M := M)
    have hnonneg :
        0 ≤ circleL2NormSq (fun t : Circle => rho (nuKappa κ z) (localOrbit κ j M G z t)) := by
      unfold circleL2NormSq
      exact integral_nonneg fun t => sq_nonneg _
    calc
      circleL2NormSq (localOrbit κ j M G z)
        ≤ 32 * circleL2NormSq (fun t : Circle => rho (nuKappa κ z) (localOrbit κ j M G z t)) := by
            exact hbase
      _ ≤ productAnnulusConstantSq d M *
            circleL2NormSq (fun t : Circle => rho (nuKappa κ z) (localOrbit κ j M G z t)) := by
            gcongr
end Hermite1DimdLEAN
end
end
end

set_option autoImplicit true
@[expose] public section
public section
open Complex MeasureTheory Real Finset
open scoped BigOperators ComplexConjugate
noncomputable section
open Hermite1DimdLEAN
namespace Hermite1DimdLEAN
theorem _root_.solution
    {d : ℕ} (hd : 1 ≤ d) (κ : MultiIndex d) (M : ℕ) (j : MultiIndex d)
    (G : FiniteHermiteSum d)
    (horth : hermiteInnerNu κ G = 0) :
    annulusMass j (evalHermiteSum κ (localPart j M G)) ≤
      productAnnulusConstantSq d M *
        defectAnnulusMass κ j (evalHermiteSum κ (localPart j M G)) := by
  classical
  let fdef : CSpace d → ENNReal := fun z =>
    Set.indicator (productAnnulus j)
      (fun z =>
        ENNReal.ofReal
          (circleL2NormSq (fun t : Circle => rho (nuKappa κ z) (localOrbit κ j M G z t)))) z
  have hconst_nonneg : 0 ≤ productAnnulusConstantSq d M :=
    productAnnulusConstantSq_nonneg d M
  have hdefMass_nonneg :
      0 ≤ defectAnnulusMass κ j (evalHermiteSum κ (localPart j M G)) := by
    unfold defectAnnulusMass
    exact integral_nonneg fun z => by by_cases hz : z ∈ productAnnulus j <;> simp [hz, sq_nonneg _]
  have hmass := annulusMass_localOrbit_lintegral (κ := κ) (j := j) (M := M) (G := G)
  have hdef := defectAnnulusMass_localOrbit_lintegral (κ := κ) (j := j) (M := M) (G := G)
  have hmainENN :
      ENNReal.ofReal (annulusMass j (evalHermiteSum κ (localPart j M G))) ≤
        ENNReal.ofReal
          (productAnnulusConstantSq d M *
            defectAnnulusMass κ j (evalHermiteSum κ (localPart j M G))) := by
    calc
      ENNReal.ofReal (annulusMass j (evalHermiteSum κ (localPart j M G)))
        = ∫⁻ z : CSpace d,
            Set.indicator (productAnnulus j)
              (fun z => ENNReal.ofReal (circleL2NormSq (localOrbit κ j M G z))) z
          ∂ gaussianMeasure d := hmass
      _ ≤ ∫⁻ z : CSpace d, ENNReal.ofReal (productAnnulusConstantSq d M) * fdef z
          ∂ gaussianMeasure d := by
            refine MeasureTheory.lintegral_mono ?_
            intro z
            by_cases hz : z ∈ productAnnulus j
            · have hpoint :=
                localOrbit_pointwise_estimate
                  (hd := hd) (κ := κ) (M := M) (j := j) (G := G) horth z
              have hpointENN :
                  ENNReal.ofReal (circleL2NormSq (localOrbit κ j M G z)) ≤
                    ENNReal.ofReal (productAnnulusConstantSq d M) *
                      ENNReal.ofReal
                        (circleL2NormSq (fun t : Circle =>
                          rho (nuKappa κ z) (localOrbit κ j M G z t))) := by
                rw [← ENNReal.ofReal_mul hconst_nonneg]
                exact ENNReal.ofReal_le_ofReal hpoint
              simpa [fdef, Set.indicator, hz] using hpointENN
            · simp [fdef, Set.indicator, hz]
      _ = ENNReal.ofReal (productAnnulusConstantSq d M) *
            ∫⁻ z : CSpace d, fdef z ∂ gaussianMeasure d := by
              exact
                (MeasureTheory.lintegral_const_mul'
                  (μ := gaussianMeasure d)
                  (r := ENNReal.ofReal (productAnnulusConstantSq d M))
                  (f := fdef)
                  (by simp))
      _ = ENNReal.ofReal (productAnnulusConstantSq d M) *
            ENNReal.ofReal (defectAnnulusMass κ j (evalHermiteSum κ (localPart j M G))) := by
              rw [← hdef]
      _ = ENNReal.ofReal
            (productAnnulusConstantSq d M *
              defectAnnulusMass κ j (evalHermiteSum κ (localPart j M G))) := by
              rw [ENNReal.ofReal_mul hconst_nonneg]
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hconst_nonneg hdefMass_nonneg)).mp hmainENN
end Hermite1DimdLEAN
