-- Prove2me | solution 1 for ReciprocityTheory.AnForm.M.PLAux.pl_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:59:28.826878+00:00
-- url     : https://prove2.me/submissions/33076e4f-2a58-47f7-a027-b13e4ee463cb

import Definitions.hex_5f.hex_80.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffMulOfTsupport
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_57.hex_38.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LogInt
import Definitions.hex_d1.hex_6e.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_AtlasIndep
import Definitions.hex_30.hex_78.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_ProjectiveLineZeroFormHolds
import Definitions.hex_a6.hex_40.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsCompatChartChart
import Theorems.hex_9e.hex_d9.Thm_ReciprocityTheory_AnForm_M_PLAux_isCompatChart_chart
import Theorems.hex_51.hex_29.Thm_ReciprocityTheory_AnForm_A_ae_coord_ne_zero
import Theorems.hex_33.hex_70.Thm_ReciprocityTheory_AnForm_A_log_norm_integral_formula_snc
import Theorems.hex_a2.hex_1d.Thm_ReciprocityTheory_AnForm_A_maDens_cons_eq_zero
import Theorems.hex_05.hex_6f.Thm_ReciprocityTheory_AnForm_M_PLAux_ae_coord_ne_zero
import Theorems.hex_3b.hex_bf.Thm_ReciprocityTheory_AnForm_M_PLAux_analyticAt_compat_fun
import Theorems.hex_0e.hex_69.Thm_ReciprocityTheory_AnForm_M_PLAux_contDiffOn_compat
import Theorems.hex_68.hex_b8.Thm_ReciprocityTheory_AnForm_M_PLAux_contDiff_chartExt
import Theorems.hex_d9.hex_f8.Thm_ReciprocityTheory_AnForm_M_PLAux_contDiff_mul_of_tsupport
import Theorems.hex_1a.hex_31.Thm_ReciprocityTheory_AnForm_M_PLAux_exists_cutoff
import Theorems.hex_0d.hex_6d.Thm_ReciprocityTheory_AnForm_M_PLAux_locDens_cons_ofFun_eq_zero
import Theorems.hex_b4.hex_9f.Thm_ReciprocityTheory_AnForm_M_PLAux_mInt_congr
import Theorems.hex_88.hex_1e.Thm_ReciprocityTheory_AnForm_M_PLAux_maDens_congr_germ
import Theorems.hex_49.hex_bc.Thm_ReciprocityTheory_AnForm_M_PLAux_maDens_cons_eq_zero
import Theorems.hex_36.hex_a8.Thm_ReciprocityTheory_AnForm_M_PLAux_smooth_chartPush
import Theorems.hex_75.hex_22.Thm_ReciprocityTheory_AnForm_M_PLAux_smooth_continuous
import Theorems.hex_3f.hex_26.Thm_ReciprocityTheory_AnForm_M_PLAux_tsupport_chartPush_source
import Theorems.hex_bc.hex_a1.Thm_ReciprocityTheory_AnForm_M_atlasOfCompat
import Theorems.hex_0d.hex_02.Thm_ReciprocityTheory_AnForm_M_existsPartition
import Theorems.hex_e5.hex_2a.Thm_ReciprocityTheory_AnForm_M_isPotential_ofFun
import Theorems.hex_ee.hex_77.Thm_ReciprocityTheory_AnForm_M_isPotential_of_compatible
import Theorems.hex_05.hex_8d.Thm_ReciprocityTheory_AnForm_M_locDensBase
import Theorems.hex_03.hex_a7.Thm_ReciprocityTheory_AnForm_M_localSymm
import Theorems.hex_8f.hex_03.Thm_ReciprocityTheory_AnForm_M_logNormSecLocal
import Theorems.hex_c9.hex_b6.Thm_ReciprocityTheory_AnForm_M_mIntAtlasIndep
import Theorems.hex_cf.hex_09.Thm_ReciprocityTheory_AnForm_M_mIntLocalize
import Theorems.hex_3d.hex_0c.Thm_ReciprocityTheory_AnForm_M_mIntegrableCont
import Theorems.hex_03.hex_3a.Thm_ReciprocityTheory_AnForm_M_mIntegrableMul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.M.PLAux
open MeasureTheory FinHolAtlas Filter Topology
open ReciprocityTheory.AnForm.A (hypInclAt densHypAt densV PoincareLelongData log_norm_integral_formula_snc)
open scoped ContDiff
noncomputable section
variable {e : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
namespace ReciprocityTheory.AnForm.M.PLAux
theorem _root_.solution (A : FinHolAtlas (e + 1) X) (L : LocPot X) (s : X → X → ℂ)
    (hL : IsPotential A L) (hs : IsSection A L s)
    (hℓ : ∀ Φ' : Fin (e + 1) → LocPot X, (∀ i, IsPotential A (Φ' i)) →
      MIntegrable A Φ' (logNormSec L s))
    (Φ : Fin e → LocPot X) (hΦ : ∀ k, IsPotential A (Φ k)) (x : X)
    (ψ : OpenPartialHomeomorph X (Fin (e + 1) → ℂ)) (hψ : IsCompatChart A ψ)
    (hψL : ψ.source ⊆ L.U x) (u : X → ℂ) (hu : A.HoloOn ψ.source u)
    (hu0 : ∀ p ∈ ψ.source, u p ≠ 0) (M : Fin (e + 1) → ℤ)
    (hsu : ∀ p ∈ ψ.source, s x p = u p * ∏ i, ψ p i ^ M i) {V : Set X} (hV : IsOpen V)
    (hVψ : V ⊆ ψ.source) (hVΦ : ∀ k, V ⊆ (Φ k).U x) {v : X → ℝ} (hv : A.Smooth v)
    (hvV : tsupport v ⊆ V) :
    mInt A (Fin.cons (LocPot.ofFun v) Φ) (logNormSec L s) =
      ∑ i, (M i : ℝ) * (∫ w, chartExt ψ v (hypInclAt i w) *
        densHypAt i (fun k => (Φ k).φ x ∘ ψ.symm) w) - mInt A (Fin.cons L Φ) v := by
  classical

  have hcomp : ∀ i, IsCompatChart A
      ((Fin.cons ψ A.chart : Fin (A.n + 1) → OpenPartialHomeomorph X (Fin (e + 1) → ℂ)) i) := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hψ
    · simpa using isCompatChart_chart A j
  obtain ⟨A', hAA', hin, -⟩ := atlasOfCompat A _ hcomp
    (fun p => ⟨(A.cover p).choose.succ, by simpa using (A.cover p).choose_spec⟩)
  obtain ⟨j0, hj0⟩ := hin 0
  simp only [Fin.cons_zero] at hj0
  set Φv : Fin (e + 1) → LocPot X := Fin.cons (LocPot.ofFun v) Φ with hΦvd
  have hΦv : ∀ i, IsPotential A (Φv i) := by
    intro i
    refine Fin.cases ?_ (fun k => ?_) i
    · exact isPotential_ofFun A v hv
    · exact hΦ k
  have hΦv' : ∀ i, IsPotential A' (Φv i) := fun i => isPotential_of_compatible hAA' (hΦv i)
  set ℓ := logNormSec L s with hℓd
  obtain ⟨hℓ', hAA'eq⟩ := mIntAtlasIndep A A' hAA' Φv hΦv ℓ (hℓ Φv hΦv)
  have hne : Nonempty (ChartPartition A') := existsPartition A'

  have hvs : tsupport v ⊆ ψ.source := hvV.trans hVψ
  obtain ⟨hv'C, hKc, hv'K⟩ := contDiff_chartExt hψ hv hvs
  have hU' : IsOpen (ψ '' V) := ψ.isOpen_image_of_subset_source hV hVψ
  have hKU : ψ '' tsupport v ⊆ ψ '' V := Set.image_mono hvV
  have hU'T : ψ '' V ⊆ ψ.target := by rintro _ ⟨p, hp, rfl⟩; exact ψ.map_source (hVψ hp)
  have hKT : ψ '' tsupport v ⊆ ψ.target := hKU.trans hU'T
  obtain ⟨ρt, hρC, hρc, hρU, O, hO, hKO, hO1⟩ := exists_cutoff hKc hU' hKU
  have hφL : ContDiffOn ℝ ∞ (L.φ x ∘ ψ.symm) ψ.target :=
    (contDiffOn_compat hψ (L.isOpen_U x) (hL.1 x)).mono fun y hy => ⟨hy, hψL (ψ.map_target hy)⟩
  have hFwC : ContDiff ℝ ∞ (fun y => ρt y * (L.φ x ∘ ψ.symm) y) :=
    contDiff_mul_of_tsupport ψ.open_target hρC (hρU.trans hU'T) hφL
  have hFwt : tsupport (fun y => ρt y * (L.φ x ∘ ψ.symm) y) ⊆ tsupport ρt :=
    tsupport_mul_subset_left
  have hFwc : IsCompact (tsupport (fun y => ρt y * (L.φ x ∘ ψ.symm) y)) :=
    hρc.of_isClosed_subset (isClosed_tsupport _) hFwt
  set ρ := chartPush ψ ρt with hρd
  set w := chartPush ψ (fun y => ρt y * (L.φ x ∘ ψ.symm) y) with hwd
  have hρs : A.Smooth ρ := smooth_chartPush hψ hρC hρc (hρU.trans hU'T)
  have hws : A.Smooth w := smooth_chartPush hψ hFwC hFwc (hFwt.trans (hρU.trans hU'T))
  have hwsupp : tsupport w ⊆ ψ.source :=
    tsupport_chartPush_source ψ hFwc (hFwt.trans (hρU.trans hU'T))
  have hρsupp : tsupport ρ ⊆ ψ.source := tsupport_chartPush_source ψ hρc (hρU.trans hU'T)
  have hρ1 : ∀ p ∈ tsupport v, ρ p = 1 := fun p hp => by
    simp only [hρd, chartPush, Set.indicator_of_mem (hvs hp), Function.comp_apply]
    exact hO1 _ (hKO ⟨p, hp, rfl⟩)
  have hwL : ∀ p ∈ ψ.source, ψ p ∈ O → w p = L.φ x p := fun p hp hpO => by
    simp only [hwd, chartPush, Set.indicator_of_mem hp, Function.comp_apply, hO1 _ hpO, one_mul,
      ψ.left_inv hp]

  have hD0 : ∀ y ∈ ψ.target, ψ.symm y ∉ tsupport v → locDens A' Φv j0 y = 0 := by
    intro y hy hp
    exact locDens_cons_ofFun_eq_zero (A := A') v Φ j0 (by rw [hj0]; exact hy) (by rw [hj0]; exact hp)
  have hDK : ∀ y ∈ ψ.target, y ∉ ψ '' tsupport v → locDens A' Φv j0 y = 0 := by
    intro y hy hyK
    exact hD0 y hy fun hp => hyK ⟨_, hp, ψ.right_inv hy⟩

  have hb : mInt A' Φv ℓ = mInt A' Φv (fun p => ρ p * ℓ p) := by
    apply mInt_congr
    intro j y hy
    by_cases hp : (A'.chart j).symm y ∈ tsupport v
    · rw [hρ1 _ hp, one_mul]
    · have h0 : locDens A' Φv j y = 0 := locDens_cons_ofFun_eq_zero v Φ j hy hp
      rw [h0, mul_zero, mul_zero]
  have hmiρ : MIntegrable A' Φv (fun p => ρ p * ℓ p) :=
    mIntegrableMul A' Φv ℓ ρ hℓ' (smooth_continuous hρs)
  have hc : mInt A' Φv (fun p => ρ p * ℓ p) =
      ∫ y in ψ.target, ρ (ψ.symm y) * ℓ (ψ.symm y) * locDens A' Φv j0 y := by
    unfold mInt
    rw [dif_pos hne, mIntLocalize A' hne.some Φv hΦv' j0 (fun p => ρ p * ℓ p)
      (by rw [hj0]; exact tsupport_mul_subset_left.trans hρsupp) hmiρ, hj0]

  have hG1 : IntegrableOn (fun y => ρ (ψ.symm y) * ℓ (ψ.symm y) * locDens A' Φv j0 y) ψ.target := by
    have h := hmiρ j0 _ (by rw [hj0]; exact hKT) hKc
    rw [hj0] at h
    refine h.of_forall_sdiff_eq_zero ψ.open_target.measurableSet ?_
    rintro y ⟨hy, hyK⟩
    show ρ (ψ.symm y) * ℓ (ψ.symm y) * locDens A' Φv j0 y = 0
    rw [hDK y hy hyK, mul_zero]
  have hmiw : MIntegrable A' Φv w := mIntegrableCont A' Φv hΦv' w (smooth_continuous hws)
  have hG2 : IntegrableOn (fun y => w (ψ.symm y) * locDens A' Φv j0 y) ψ.target := by
    have h := hmiw j0 _ (by rw [hj0]; exact hKT) hKc
    rw [hj0] at h
    refine h.of_forall_sdiff_eq_zero ψ.open_target.measurableSet ?_
    rintro y ⟨hy, hyK⟩
    show w (ψ.symm y) * locDens A' Φv j0 y = 0
    rw [hDK y hy hyK, mul_zero]

  have hae : ∀ᵐ y ∂(volume.restrict ψ.target),
      Real.log ‖u (ψ.symm y) * ∏ i, y i ^ M i‖ * locDens A' Φv j0 y =
        ρ (ψ.symm y) * ℓ (ψ.symm y) * locDens A' Φv j0 y + w (ψ.symm y) * locDens A' Φv j0 y := by
    filter_upwards [ae_restrict_mem ψ.open_target.measurableSet,
      ae_restrict_of_ae ae_coord_ne_zero] with y hy hy0
    by_cases hp : ψ.symm y ∈ tsupport v
    · have hps : ψ.symm y ∈ ψ.source := hvs hp
      have hψp : ψ (ψ.symm y) = y := ψ.right_inv hy
      have hprod : ∏ i, y i ^ M i ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hy0 i)
      have hsx : s x (ψ.symm y) = u (ψ.symm y) * ∏ i, y i ^ M i := by rw [hsu _ hps, hψp]
      have hsx0 : s x (ψ.symm y) ≠ 0 := by rw [hsx]; exact mul_ne_zero (hu0 _ hps) hprod
      have hℓp : ℓ (ψ.symm y) = Real.log ‖s x (ψ.symm y)‖ - L.φ x (ψ.symm y) :=
        logNormSecLocal A L s x _ hs (hψL hps) hsx0
      have hwp : w (ψ.symm y) = L.φ x (ψ.symm y) :=
        hwL _ hps (by rw [hψp]; exact hKO ⟨_, hp, hψp⟩)
      rw [hρ1 _ hp, hℓp, hwp, hsx]
      ring
    · rw [hD0 y hy hp]
      ring
  have hsplit : ∫ y in ψ.target, ρ (ψ.symm y) * ℓ (ψ.symm y) * locDens A' Φv j0 y =
      (∫ y in ψ.target, Real.log ‖u (ψ.symm y) * ∏ i, y i ^ M i‖ * locDens A' Φv j0 y) -
        ∫ y in ψ.target, w (ψ.symm y) * locDens A' Φv j0 y := by
    have h := integral_congr_ae hae
    rw [integral_add hG1 hG2] at h
    rw [h]
    ring

  have hφ' : ∀ k, ContDiffOn ℝ ∞ ((Φ k).φ x ∘ ψ.symm) (ψ '' V) := by
    intro k
    refine (contDiffOn_compat hψ ((Φ k).isOpen_U x) ((hΦ k).1 x)).mono ?_
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨ψ.map_source (hVψ hp), by simpa [ψ.left_inv (hVψ hp)] using hVΦ k hp⟩
  have hu' : DifferentiableOn ℂ (u ∘ ψ.symm) (ψ '' V) := fun y hy =>
    (analyticAt_compat_fun hψ hu (hU'T hy) (ψ.map_target (hU'T hy))).differentiableAt.differentiableWithinAt
  have hu'0 : ∀ y ∈ ψ '' V, (u ∘ ψ.symm) y ≠ 0 := fun y hy => hu0 _ (ψ.map_target (hU'T hy))
  have hyp : PoincareLelongData (ψ '' V) (chartExt ψ v) (fun k => (Φ k).φ x ∘ ψ.symm) :=
    ⟨hU', hv'C.of_le (WithTop.coe_le_coe.2 le_top),
      hKc.of_isClosed_subset (isClosed_tsupport _) hv'K, hv'K.trans hKU, hφ'⟩
  obtain ⟨-, hPL⟩ := log_norm_integral_formula_snc e M (ψ '' V) (chartExt ψ v) _ (u ∘ ψ.symm) hyp hu' hu'0
  have hdens0 : ∀ y, y ∉ ψ '' tsupport v →
      densV (chartExt ψ v) (fun k => (Φ k).φ x ∘ ψ.symm) y = 0 := by
    intro y hy
    apply maDens_cons_eq_zero
    filter_upwards [hKc.isClosed.isOpen_compl.mem_nhds hy] with y' hy'
    exact image_eq_zero_of_notMem_tsupport fun h => hy' (hv'K h)
  have hDeq : ∀ y ∈ ψ.target,
      locDens A' Φv j0 y = densV (chartExt ψ v) (fun k => (Φ k).φ x ∘ ψ.symm) y := by
    intro y hy
    by_cases hyK : y ∈ ψ '' tsupport v
    · obtain ⟨p, hp, hpy⟩ := hyK
      have hps : p ∈ ψ.source := hvs hp
      have hsy : ψ.symm y = p := by rw [← hpy, ψ.left_inv hps]
      rw [locDensBase A' Φv hΦv' j0 y (by rw [hj0]; exact hy)
        (Fin.cons p (fun _ => x)) ?_]
      · unfold densV
        apply maDens_congr_germ
        intro i
        refine Fin.cases ?_ (fun k => ?_) i
        · filter_upwards [ψ.open_target.mem_nhds hy] with y' hy'
          simp [hΦvd, hj0, chartExt, Set.indicator_of_mem hy', LocPot.ofFun]
        · filter_upwards with y'
          simp [hΦvd, hj0]
      · intro i
        refine Fin.cases ?_ (fun k => ?_) i
        · simp [hΦvd, LocPot.ofFun]
        · simpa [hΦvd, hj0, hsy] using hVΦ k (hvV hp)
    · rw [hDK y hy hyK, hdens0 y hyK]
  have he : ∫ y in ψ.target, Real.log ‖u (ψ.symm y) * ∏ i, y i ^ M i‖ * locDens A' Φv j0 y =
      ∑ i, (M i : ℝ) * ∫ w, chartExt ψ v (hypInclAt i w) *
        densHypAt i (fun k => (Φ k).φ x ∘ ψ.symm) w := by
    rw [← hPL]
    calc _ = ∫ y in ψ.target, Real.log ‖(u ∘ ψ.symm) y * ∏ i, y i ^ M i‖ *
          densV (chartExt ψ v) (fun k => (Φ k).φ x ∘ ψ.symm) y :=
          setIntegral_congr_fun ψ.open_target.measurableSet (fun y hy => by
            simp only [Function.comp_apply]; rw [hDeq y hy])
      _ = _ := by
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
        have hyK : y ∉ ψ '' tsupport v := fun h => hy (hKT h)
        rw [hdens0 y hyK, mul_zero]

  have hΦw : ∀ i, IsPotential A ((Fin.cons (LocPot.ofFun w) Φ : Fin (e + 1) → LocPot X) i) := by
    intro i
    refine Fin.cases ?_ (fun k => ?_) i
    · exact isPotential_ofFun A w hws
    · exact hΦ k
  have hΦL : ∀ i, IsPotential A ((Fin.cons L Φ : Fin (e + 1) → LocPot X) i) := by
    intro i
    refine Fin.cases ?_ (fun k => ?_) i
    · exact hL
    · exact hΦ k
  have hf1 : ∫ y in ψ.target, w (ψ.symm y) * locDens A' Φv j0 y = mInt A' Φv w := by
    unfold mInt
    rw [dif_pos hne, mIntLocalize A' hne.some Φv hΦv' j0 w (by rw [hj0]; exact hwsupp) hmiw, hj0]
  have hf2 : mInt A' Φv w = mInt A' (Fin.cons (LocPot.ofFun w) Φ) v :=
    (localSymm A' j0 v w (smoothOn_of_compatible hAA' isOpen_univ hv)
      (smoothOn_of_compatible hAA' isOpen_univ hws) (by rw [hj0]; exact hvs) Φ
      (fun k => isPotential_of_compatible hAA' (hΦ k))).symm
  have hf3 : mInt A' (Fin.cons (LocPot.ofFun w) Φ) v = mInt A (Fin.cons (LocPot.ofFun w) Φ) v :=
    ((mIntAtlasIndep A A' hAA' _ hΦw v (mIntegrableCont A _ hΦw v (smooth_continuous hv))).2).symm
  have hf4 : mInt A (Fin.cons (LocPot.ofFun w) Φ) v = mInt A (Fin.cons L Φ) v := by
    apply mInt_congr
    intro j y hy
    by_cases hp : v ((A.chart j).symm y) = 0
    · rw [hp, zero_mul, zero_mul]
    · congr 1
      have hpt : (A.chart j).symm y ∈ tsupport v := subset_tsupport _ hp
      have hps := hvs hpt
      rw [locDensBase A _ hΦL j y hy (Fin.cons x (fun _ => (A.chart j).symm y)) ?_]
      · unfold locDens
        apply maDens_congr_germ
        intro i
        refine Fin.cases ?_ (fun k => ?_) i
        · have hN : IsOpen (ψ.source ∩ ψ ⁻¹' O) :=
            ψ.continuousOn.isOpen_inter_preimage ψ.open_source hO
          have hpN : (A.chart j).symm y ∈ ψ.source ∩ ψ ⁻¹' O := ⟨hps, hKO ⟨_, hpt, rfl⟩⟩
          filter_upwards [((A.chart j).continuousOn_symm.isOpen_inter_preimage
            (A.chart j).open_target hN).mem_nhds ⟨hy, hpN⟩] with y' hy'
          simpa [LocPot.ofFun] using hwL _ hy'.2.1 hy'.2.2
        · filter_upwards with y'
          simp
      · intro i
        refine Fin.cases ?_ (fun k => ?_) i
        · simpa using hψL hps
        · simpa using (Φ k).mem_U _
  rw [hAA'eq, hb, hc, hsplit, he, hf1, hf2, hf3, hf4]
end ReciprocityTheory.AnForm.M.PLAux
