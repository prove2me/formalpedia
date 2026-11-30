-- Prove2me | solution 2 for TowardsGRH_08749570697994.dirichlet_zero_free_bound
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-30T03:51:09.800619+00:00
-- url     : https://prove2.me/submissions/2b1ffd78-3c62-4381-a163-7590d023f02e

-- Retuned transport proof at 0.8749570697994, based on LW56e2 and OpenAI.
-- The high estimate is consumed as a published theorem.
-- This proof retains the checked data, moment, and low-bound construction.
import Mathlib
import Definitions.hex_17.hex_60.Def_Transport_PhysicalAnalytic_HeckeBridge
import Theorems.hex_f1.hex_c0.Thm_RH_Transport_PhysicalHigh_fixed_high_bound_at_08749570697994
import Theorems.hex_bd.hex_17.Thm_OAI_SevenEighths_HeckeFamily_LFunction_ne_zero_of_one_le_re
import Theorems.hex_b0.hex_26.Thm_OAI_SevenEighths_Parameters_exists_detector_scales
import Theorems.hex_b6.hex_e0.Thm_OAI_SevenEighths_ProbePhysical_transport_original_ray_compensatedPhysicalProbe_low_loss
import Theorems.hex_dd.hex_92.Thm_RH_Transport_Geometry_signal_eq
import Theorems.hex_20.hex_86.Thm_RH_Transport_PhysicalAnalytic_actual_source_analytic_transported
import Theorems.hex_1d.hex_45.Thm_RH_Transport_PhysicalAnalytic_dirichlet_of_hecke_at_boundary
import Theorems.hex_2f.hex_38.Thm_RH_Transport_PhysicalAnalytic_hecke_beta_le_boundary
import Theorems.hex_c3.hex_85.Thm_RH_Transport_PhysicalHigh_actual_plain_inputs
import Theorems.hex_da.hex_80.Thm_RH_Transport_PhysicalHigh_actual_ray_normalizer_inverse
import Theorems.hex_0d.hex_d7.Thm_RH_Transport_PhysicalHigh_actual_source_moments_from_inputs
import Theorems.hex_c5.hex_d0.Thm_RH_Transport_PhysicalHigh_distinct_slots_for_size
import Theorems.hex_fc.hex_cf.Thm_RH_Transport_PhysicalHigh_exists_tuned_count_parameters
import Theorems.hex_7c.hex_30.Thm_RH_Transport_PhysicalHigh_exists_tuned_source_data
import Theorems.hex_61.hex_82.Thm_RH_Transport_original_hecke_boundary

-- RH.Transport.TunedCandidate.boundary_value
section
set_option autoImplicit false
open RH RH.Transport RH.Transport.RetunedCandidate
open RH.Transport.LocalBounds
noncomputable section
namespace RH.Transport.RetunedCandidate
end RH.Transport.RetunedCandidate
end
end

-- RH.Transport.TunedCandidate.signalAt_eq
section
set_option autoImplicit false
open RH RH.Transport RH.Transport.RetunedCandidate
open RH.Transport.LocalBounds
noncomputable section
namespace RH.Transport.RetunedCandidate
theorem _root_.UniformRecordAtCandidate.Nd7afead500294b53a02812f6c7c1108a (e b s : ℝ) : signalAt e b s = s - 2 / 3 - b / 6 := by
  dsimp [signalAt, lxAt, hAt]
  ring
end RH.Transport.RetunedCandidate
end
end

-- RH.Transport.TunedCandidate.signal_eq
section
private theorem RH.Transport.RetunedCandidate.signalAt_eq : type_of% @UniformRecordAtCandidate.Nd7afead500294b53a02812f6c7c1108a := @UniformRecordAtCandidate.Nd7afead500294b53a02812f6c7c1108a
set_option autoImplicit false
open RH RH.Transport RH.Transport.RetunedCandidate
open RH.Transport.LocalBounds
noncomputable section
namespace RH.Transport.RetunedCandidate
theorem _root_.UniformRecordAtCandidate.Nacba6d7f4f804a1d9fd1a4fd8ceca3eb (s : ℝ) : signal s = s - 2 / 3 - b / 6 :=
  signalAt_eq ell b s
end RH.Transport.RetunedCandidate
end
end

-- RH.Transport.TunedCandidate.signal_intercept_value
section
private theorem RH.Transport.RetunedCandidate.signal_eq : type_of% @UniformRecordAtCandidate.Nacba6d7f4f804a1d9fd1a4fd8ceca3eb := @UniformRecordAtCandidate.Nacba6d7f4f804a1d9fd1a4fd8ceca3eb
set_option autoImplicit false
open RH RH.Transport RH.Transport.RetunedCandidate
open RH.Transport.LocalBounds
noncomputable section
namespace RH.Transport.RetunedCandidate
theorem _root_.UniformRecordAtCandidate.N5e03efda2bf049aa819c33134fe48367 (s : ℝ) :
    signal s = s - 2147607 / 3125000 := by
  rw [signal_eq]
  norm_num [b]
  ring
end RH.Transport.RetunedCandidate
end
end

-- RH.Transport.TunedCandidate.boundaryAt_eq_geometry
section
set_option autoImplicit false
open RH RH.Transport RH.Transport.RetunedCandidate
open RH.Transport.LocalBounds
noncomputable section
namespace RH.Transport.RetunedCandidate
theorem _root_.UniformRecordAtCandidate.Nce900c67bdde43478190d457b9a1886c (p : ℝ) :
    boundaryAt (Geometry.ell p) = Geometry.boundary p := by
  dsimp [boundaryAt, Geometry.ell, Geometry.boundary]
  ring
end RH.Transport.RetunedCandidate
end
end

-- RH.Transport.TunedCandidate.boundary_eq_geometry
section
private theorem RH.Transport.RetunedCandidate.boundaryAt_eq_geometry : type_of% @UniformRecordAtCandidate.Nce900c67bdde43478190d457b9a1886c := @UniformRecordAtCandidate.Nce900c67bdde43478190d457b9a1886c
set_option autoImplicit false
open RH RH.Transport RH.Transport.RetunedCandidate
open RH.Transport.LocalBounds
noncomputable section
namespace RH.Transport.RetunedCandidate
end RH.Transport.RetunedCandidate
end
end

-- RH.Transport.TunedCandidate.p_lt_one_thousandth
section
set_option autoImplicit false
open RH RH.Transport RH.Transport.RetunedCandidate
open RH.Transport.LocalBounds
noncomputable section
namespace RH.Transport.RetunedCandidate
end RH.Transport.RetunedCandidate
end
end

namespace RH.Transport.RetunedCandidate
private theorem boundary_eq_geometry : B = Geometry.boundary p :=
  boundaryAt_eq_geometry p
private theorem boundary_value : B = 4374785348997 / 5000000000000 := by
  norm_num [B, boundaryAt, ell, Geometry.ell, p]
private theorem p_lt_one_thousandth : p < 1 / 1000 := by
  norm_num [p]
end RH.Transport.RetunedCandidate

-- RH.Transport.PhysicalHigh.fine_even_slot_count
section
set_option autoImplicit false
open RH RH.Transport RH.Transport.PhysicalHigh
noncomputable section
open scoped BigOperators
namespace RH.Transport.PhysicalHigh
theorem _root_.UniformRecordAtCandidate.Nac9c436dfd91402ea7bcd01c3cc7b9eb (cap : ℝ) (hcap : 0 < cap) (Kmin : ℕ) :
    ∃ K : ℕ, Kmin ≤ K ∧ 0 < K ∧ Even K ∧
      2 * RetunedCandidate.ell / K ≤ cap := by
  have ht : 0 < RetunedCandidate.ell := by
    norm_num [RetunedCandidate.ell, Geometry.ell, RetunedCandidate.p]
  obtain ⟨n, hn⟩ := exists_nat_gt (max (2 * RetunedCandidate.ell / cap) (Kmin : ℝ))
  have hnc : 2 * RetunedCandidate.ell / cap < (n : ℝ) :=
    (le_max_left _ _).trans_lt hn
  have hnk : (Kmin : ℝ) < (n : ℝ) := (le_max_right _ _).trans_lt hn
  have hnpos : 0 < n := by
    have : (0 : ℝ) < n := (div_pos (by positivity) hcap).trans hnc
    exact_mod_cast this
  have hK : 0 < 2 * n := by omega
  have hKp : (0 : ℝ) < (2 * n : ℕ) := by exact_mod_cast hK
  have hcapK : 2 * RetunedCandidate.ell / (2 * n : ℕ) ≤ cap := by
    apply (div_le_iff₀ hKp).mpr
    have hh := (div_lt_iff₀ hcap).mp hnc
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    norm_num only [Nat.cast_mul, Nat.cast_ofNat]
    nlinarith
  refine ⟨2 * n, ?_, hK, ⟨n, by omega⟩, hcapK⟩
  have : Kmin < n := by exact_mod_cast hnk
  omega
end RH.Transport.PhysicalHigh
end
end

-- RH.Transport.PhysicalHigh.exists_detector_scales_after_slots
section
set_option autoImplicit false
open RH RH.Transport RH.Transport.PhysicalHigh
noncomputable section
open scoped BigOperators
namespace RH.Transport.PhysicalHigh
theorem _root_.UniformRecordAtCandidate.N7aa91d42fe904598bd0c1d924c49e29c
    (t rmin ellMin allowance : ℝ) (K : ℕ)
    (ht : 0 < t) (ht1 : t ≤ 1) (hr : 0 < rmin)
    (hell : 0 < ellMin) (ha : 0 < allowance) :
    Nonempty (RetunedDetectorScales t K rmin ellMin allowance) := by
  let small := min allowance (t / ((K : ℝ) + 2000))
  have hsmall : 0 < small := lt_min ha (div_pos ht (by positivity))
  have hsa : small ≤ allowance := min_le_left _ _
  have hst : small ≤ t / ((K : ℝ) + 2000) := min_le_right _ _
  have hst0 : small ≤ t / 2000 := hst.trans
    (div_le_div_of_nonneg_left ht.le (by norm_num)
      (by linarith [Nat.cast_nonneg (α := ℝ) K]))
  obtain ⟨ε,e,κ,cost,τ₀,hε,hε1,hεgap,hεa,he,he1,heell,hea,hκ,hκ1,hcost,
      hdet,hphase,_,_,_,_,_⟩ :=
    OAI.SevenEighths.Parameters.exists_detector_scales t rmin t (1/200) t ellMin small 0
      ht.le hr ht (by norm_num) ht hell hsmall (by norm_num)
  let eps := small / 2
  have heps : 0 < eps := by dsimp [eps]; positivity
  have hepss : eps ≤ small := by dsimp [eps]; linarith only [hsmall]
  have heps1 : eps ≤ 1 := by linarith only [hepss, hst0, ht1]
  have heN : ((K : ℝ) + 2000) * eps ≤ t := by
    have h := (le_div_iff₀ (show 0 < (K : ℝ) + 2000 by positivity)).mp (hepss.trans hst)
    simpa only [mul_comm] using h
  have he8 : ((K : ℝ) + 8) * eps ≤ t := by nlinarith only [heN, heps.le]
  have het : 2000 * e ≤ t := by linarith only [hea, hst0]
  have hεt : 2000 * ε ≤ t := by linarith only [hεa, hst0]
  have htotal : RetunedCandidate.ell ≤ 1/2 := by
    norm_num [RetunedCandidate.ell, Geometry.ell, RetunedCandidate.p]
  let sigma := min (t / 2) (min (ellMin / 4) allowance)
  have hs : 0 < sigma := lt_min (by positivity) (lt_min (by positivity) ha)
  have hst2 : sigma ≤ t / 2 := min_le_left _ _
  have hsell : sigma ≤ ellMin / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hsa' : sigma ≤ allowance := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨{
    ε := ε, e := e, κ := κ, cost := cost, eps := eps, sigma := sigma
    epsilon_pos := hε, epsilon_small := hε1, epsilon_gap := hεgap
    epsilon_allowance := hεa.trans hsa
    e_pos := he, e_small := he1, e_slot := heell, e_allowance := hea.trans hsa
    kappa_pos := hκ, kappa_small := hκ1, cost_pos := hcost
    eps_pos := heps, eps_small := heps1, eps_allowance := hepss.trans hsa
    sigma_pos := hs, sigma_t := hst2, sigma_slot := hsell, sigma_allowance := hsa'
    detector_budget := by linarith only [hdet]
    phase_budget := hphase
    central_budget := ?_
    height_choice := ?_ }⟩
  · have htell : t * RetunedCandidate.ell ≤ t/2 := by nlinarith
    linarith only [hεt, het, he8, htell, ht]
  · intro J hJ
    let τ := min ((1/200 : ℝ) * cost / 16) (min (1/800) (t / (4 * (J + 7))))
    have htau : 0 < τ := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
    have hτc : τ ≤ (1/200 : ℝ) * cost / 16 := min_le_left _ _
    have hτd : τ ≤ 1/800 := (min_le_right _ _).trans (min_le_left _ _)
    have hτt : τ ≤ t / (4 * (J + 7)) := (min_le_right _ _).trans (min_le_right _ _)
    have hτJ : τ * (4 * (J + 7)) ≤ t := (le_div_iff₀ (by positivity)).mp hτt
    have hprod : 0 ≤ τ * J := mul_nonneg htau.le hJ
    have hprodeps := mul_le_mul_of_nonneg_left heps1 htau.le
    refine ⟨τ, htau, by linarith only [hτd], by linarith only [hτc, hcost],
      by nlinarith only [hτJ, hprod, htau], by nlinarith only [hτJ, hprod, htau],
      by nlinarith only [hτJ, hprod, hprodeps, htau]⟩
end RH.Transport.PhysicalHigh
end
end

-- RH.Transport.PhysicalHigh.exists_tuned_data
section
private theorem RH.Transport.PhysicalHigh.fine_even_slot_count : type_of% @UniformRecordAtCandidate.Nac9c436dfd91402ea7bcd01c3cc7b9eb := @UniformRecordAtCandidate.Nac9c436dfd91402ea7bcd01c3cc7b9eb
private theorem RH.Transport.PhysicalHigh.exists_detector_scales_after_slots : type_of% @UniformRecordAtCandidate.N7aa91d42fe904598bd0c1d924c49e29c := @UniformRecordAtCandidate.N7aa91d42fe904598bd0c1d924c49e29c
set_option autoImplicit false
section
namespace OAI
noncomputable section
namespace SevenEighths.CenteredMomentFirstSecondLossParameters
private lemma depth_covers (Mcap σ:ℝ)(hσ:0<σ):Mcap<(depth Mcap σ:ℝ)*σ/2 := by
  have hh:=Nat.le_ceil (2*Mcap/σ)
  have hn:2*Mcap≤(⌈2*Mcap/σ⌉₊:ℝ)*σ:=(div_le_iff₀ hσ).mp hh
  simp only [depth,Nat.cast_add,Nat.cast_one]
  nlinarith
end SevenEighths.CenteredMomentFirstSecondLossParameters
end
end OAI
end
section
namespace OAI
noncomputable section
namespace SevenEighths.CenteredMomentSuccessorPaidParameters
open CenteredMomentFirstSecondLossParameters
private lemma mesh_cost (kappa reserve : ℝ) (hk : 0≤kappa) (hr : 0≤ reserve) :
    kappa*(reserve/(kappa+1))≤ reserve := by
  rw [←mul_div_assoc]
  apply (div_le_iff₀ (by positivity : 0<kappa+1)).mpr
  nlinarith
end SevenEighths.CenteredMomentSuccessorPaidParameters
end
end OAI
end
section
namespace OAI
noncomputable section
open scoped Classical BigOperators
namespace SevenEighths.CenteredMomentEnergyWidthSchedule
open CenteredMomentSuccessorPaidParameters CenteredMomentFirstSecondLossParameters
private theorem bounds (M B κ ε:ℝ)(hM:0≤M)(hB:0≤B)(hκ:0≤κ)(hε:0<ε):
    0<amplification ε ∧ amplification ε≤1 ∧ amplification ε≤ε/16000 ∧
    0< reserve M B ε ∧ 0< mesh M B κ ε ∧ mesh M B κ ε≤ reserve M B ε ∧
    κ*mesh M B κ ε≤ reserve M B ε ∧
    20*reserve M B ε≤amplification ε/2 ∧
    M<width M B ε (count M ε) ∧
    loss M B ε (count M ε)≤ε/1000 :=by
  have hs:0<amplification ε:=lt_min (by norm_num) (by positivity)
  have hs1:amplification ε≤1:=min_le_left _ _
  have hse:amplification ε≤ε/16000:=min_le_right _ _
  have hn:0≤(count M ε:ℝ):=Nat.cast_nonneg _
  have hL:0<scale M B ε:=by unfold scale;positivity
  have hr:0< reserve M B ε:=lt_min (by positivity) (by positivity)
  have hrs:reserve M B ε≤amplification ε/100:=min_le_left _ _
  have hre:reserve M B ε≤ε/(1000000*scale M B ε):=min_le_right _ _
  have hp:reserve M B ε*(1000000*scale M B ε)≤ε:=
    (le_div_iff₀ (by positivity)).mp hre
  have hnL:(count M ε:ℝ)≤ scale M B ε:=by unfold scale;linarith
  have h1L:1≤ scale M B ε:=by unfold scale;linarith
  have hnR:(count M ε:ℝ)*reserve M B ε≤ε/1000000:=by
    have hh:=mul_le_mul_of_nonneg_right hnL hr.le
    nlinarith
  have hR:reserve M B ε≤ε/1000000:=by
    have hh:=mul_le_mul_of_nonneg_right h1L hr.le
    nlinarith
  have hm:0< mesh M B κ ε:=by unfold mesh;positivity
  have hmr:mesh M B κ ε≤ reserve M B ε:=by
    unfold mesh
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  have hkm:κ*mesh M B κ ε≤ reserve M B ε:=mesh_cost κ _ hκ hr.le
  have hw:M<width M B ε (count M ε):=by
    have hd:=depth_covers M (amplification ε) hs
    change M<(count M ε:ℝ)*amplification ε/2 at hd
    unfold width
    linarith
  refine ⟨hs,hs1,hse,hr,hm,hmr,hkm,by linarith,hw,?_⟩
  unfold loss
  linarith
end SevenEighths.CenteredMomentEnergyWidthSchedule
end
end OAI
end
section
namespace OAI
noncomputable section
open scoped Classical BigOperators SchwartzMap ContDiff
namespace SevenEighths.CenteredMomentEnergyProfiles
open CenteredMomentFiniteProfileExceptional CenteredMomentAllocatedNaturalSource
open CenteredMomentScaleSupremum
end SevenEighths.CenteredMomentEnergyProfiles
end
end OAI
end
section
namespace OAI
noncomputable section
namespace SevenEighths.CenteredMomentEnergyWidthRanges
open CenteredMomentEnergyProfiles CenteredMomentEnergyWidthSchedule
private lemma range_nonneg (M B L:ℝ)(hM:0≤M)(hB:0≤B)(n:ℕ):0≤ range M B L n:=by
  induction n with
  | zero=>exact zero_le_one.trans (le_max_left _ _)
  | succ n ih=>simp only [range,step];positivity
private lemma sourceCap_nonneg (M B L:ℝ)(hM:0≤M)(hB:0≤B)(n:ℕ):0≤ sourceCap M B L n:=by
  have hr:=range_nonneg M B L hM hB n
  unfold sourceCap
  positivity
end SevenEighths.CenteredMomentEnergyWidthRanges
end
end OAI
end
section
namespace RH.Transport.PhysicalHigh
noncomputable section
open scoped BigOperators
open OAI OAI.SevenEighths
open CenteredMomentEnergyWidthSchedule CenteredMomentEnergyWidthRanges
private lemma plainMesh_pos {εm:ℝ}(hεm:0<εm):0<plainMesh εm:=by
  exact (bounds 2 (finalSourceCap 2 0 1 (εm/4)) (3/4) (εm/4)
    (by norm_num) (sourceCap_nonneg 2 0 1 (by norm_num) (by norm_num) _)
    (by norm_num) (by positivity)).2.2.2.2.1
private lemma reservedLoss_pos : 0 < retunedReservedLoss := by norm_num
private lemma reservedLoss_le_one : retunedReservedLoss ≤ 1 := by norm_num
private lemma conductorCap_pos : 0 < retunedConductorCap := by
  norm_num [retunedConductorCap, RetunedCandidate.h, RetunedCandidate.hAt, RetunedCandidate.ell,
    Geometry.ell, RetunedCandidate.p, RetunedCandidate.b, RetunedCandidate.zeta]
private theorem exists_tuned_data_src (Kmin : ℕ) (allowance : ℝ) (ha : 0 < allowance) :
    Nonempty (RetunedData Kmin allowance) := by
  have htotal : 0 < RetunedCandidate.ell := by
    norm_num [RetunedCandidate.ell, Geometry.ell, RetunedCandidate.p]
  let cap := min (retunedReservedLoss / 200) (plainMesh retunedReservedLoss / 200)
  have hcap : 0 < cap := lt_min (by norm_num) (div_pos (plainMesh_pos reservedLoss_pos) (by norm_num))
  obtain ⟨K, hKmin, hK, hEven, hcapK⟩ := fine_even_slot_count cap hcap Kmin
  let ell := Classical.choose (distinct_slots_for_size RetunedCandidate.ell htotal K hK)
  have hell := Classical.choose_spec (distinct_slots_for_size RetunedCandidate.ell htotal K hK)
  have hKreal : 0 < (K : ℝ) := by exact_mod_cast hK
  let ellMin := RetunedCandidate.ell / (2 * K)
  let rmin := ellMin / retunedConductorCap
  have hmin : 0 < ellMin := div_pos htotal (by positivity)
  have hr : 0 < rmin := div_pos hmin conductorCap_pos
  obtain ⟨P⟩ := exists_detector_scales_after_slots retunedReservedLoss rmin ellMin allowance K
    reservedLoss_pos reservedLoss_le_one hr hmin ha
  refine ⟨{
    K := K, K_large := hKmin, K_pos := hK, K_even := hEven
    ell := ell, ellMin := ellMin, rmin := rmin
    ellMin_eq := rfl, rmin_eq := rfl, ellMin_pos := hmin, rmin_pos := hr
    slots_injective := hell.1, slots_sum := hell.2.1
    slots_pos := fun j => hmin.trans_le (hell.2.2 j).1
    slots_lower := fun j => (hell.2.2 j).1
    slots_upper := ?_, slots_fine := ?_, P := P }⟩
  · intro j
    have hb := ((hell.2.2 j).2.le.trans hcapK).trans (min_le_left _ _)
    change ell j ≤ retunedReservedLoss / 200 at hb
    convert hb using 1 <;> ring
  · intro j
    exact ((hell.2.2 j).2.le.trans hcapK).trans (min_le_right _ _)
end
end RH.Transport.PhysicalHigh
end
open RH RH.Transport RH.Transport.PhysicalHigh
open scoped BigOperators
noncomputable section
theorem _root_.UniformRecordAtCandidate.N551ffb0cae154f03b743c08c9bd3de8c (Kmin : ℕ) (allowance : ℝ) (ha : 0 < allowance) :
    Nonempty (RetunedData Kmin allowance) :=
  RH.Transport.PhysicalHigh.exists_tuned_data_src Kmin allowance ha
end
end

-- RH.Transport.PhysicalHigh.data_chosen_moments
section
set_option autoImplicit false
section
namespace OAI
noncomputable section
open scoped Classical BigOperators
open Set
namespace SevenEighths.ProbeFinalAssembly
open HeckeFamily HeckeInverseAmplification HeckeDetectorRawFiber HeckeDetectorBatch
open ProbeHighRowFamily
private lemma rawMoment_mono_constant {data : RowData} {W : ℝ→ℂ} {c κ C D : ℝ}
    (h : RawMoment data W c κ C) (hCD : C≤D) : RawMoment data W c κ D := by
  intro H X hH hX hsize rows hrows
  apply (h H X hH hX hsize rows hrows).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCD (by linarith)) (by positivity)
private lemma moments_mono_constant {M : Ideal O} [NeZero M] {H : Subgroup (O ⧸ M)ˣ}
    {Label Slot : Type*} {U a ε tstar T allowance : ℝ} {i : ℕ}
    {F : Fiber M H Label Slot U a ε tstar T allowance i}
    {Δ c κ C D height εm : ℝ} (hU : 0≤U) (h : Moments F Δ c κ C height εm) (hCD : C≤D) :
    Moments F Δ c κ D height εm := by
  constructor
  · intro n hn s hs t ht
    exact ⟨rawMoment_mono_constant (h.inverse_raw n hn s hs t ht).1 hCD,
      rawMoment_mono_constant (h.inverse_raw n hn s hs t ht).2 hCD⟩
  · intro selected hsel hcap1 hcap2 n hn s hs t ht
    exact (h.inverse_marked selected hsel hcap1 hcap2 n hn s hs t ht).trans
      (mul_le_mul_of_nonneg_right hCD (Real.rpow_nonneg hU _))
  · intro selected hsel hcap j k hj s hs t ht
    exact (h.plain_marked selected hsel hcap j k hj s hs t ht).trans
      (mul_le_mul_of_nonneg_right hCD (Real.rpow_nonneg hU _))
  · intro j k hj s hs t ht
    exact (h.plain_unmarked j k hj s hs t ht).trans
      (mul_le_mul_of_nonneg_right hCD (Real.rpow_nonneg hU _))
private lemma sourceMomentsAt_mono_constant (M : Ideal O) [NeZero M]
    (H : Subgroup (O ⧸ M)ˣ) (hH : RayOrthogonality.globalUnits M≤H)
    {N : ℕ} (S : Finset (Ideal O)) (hS : ∀P∈S,Prime P)
    (η : Character) (rows : Finset FreeRow) (ell : Fin N→ℝ) (W : Fin N→ℝ→ℂ)
    (Z d a ε τ dmax b slotMesh binWidth : ℝ) (i : ℕ) (z : ℂ)
    (Δ c κ C D height εm : ℝ) (hZ : 0≤Z) (hCD : C≤D)
    (h : SourceMomentsAt M H hH S hS η rows ell W Z d a ε τ dmax b slotMesh binWidth i z Δ c κ C height εm) :
    SourceMomentsAt M H hH S hS η rows ell W Z d a ε τ dmax b slotMesh binWidth i z Δ c κ D height εm := by
  intro q B hrows hdata hrev hslots hwidth hprof hupp hext hmesh hbin hfam bin j J K hne
  exact moments_mono_constant (Real.rpow_nonneg hZ _)
    (h q B hrows hdata hrev hslots hwidth hprof hupp hext hmesh hbin hfam bin j J K hne) hCD
end SevenEighths.ProbeFinalAssembly
end
end OAI
end
open RH RH.Transport RH.Transport.PhysicalHigh
open scoped Classical
open Filter
open OAI OAI.SevenEighths
open HeckeFamily ProbeFinalAssembly ProbeHighRowFamily HeckeInverseAmplification
open Parameters
noncomputable section
namespace RH.Transport.PhysicalHigh.DataMoments
private lemma polynomial_height_absorption (C Z τ J t : ℝ)
    (hC : 0≤C) (hZ : 1≤Z) (hτ : 0≤τ) (hJ : 0≤J) (hbudget : 2*τ*(1+J)≤t) :
    C*(1+Z^(2*τ))^J≤(C*2^J)*Z^t := by
  have hZp : 0<Z := zero_lt_one.trans_le hZ
  have hscale : 1≤Z^(2*τ) := Real.one_le_rpow hZ (by positivity)
  calc
    _≤C*(2*Z^(2*τ))^J := by gcongr;linarith
    _=(C*2^J)*Z^(2*τ*J) := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) (Real.rpow_nonneg hZp.le _),←Real.rpow_mul hZp.le]
      ring
    _≤(C*2^J)*Z^t := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.rpow_le_rpow_of_exponent_le hZ (by nlinarith)
private theorem actual_chosen_moments {Δ : ℝ} {D : HighData Δ} (F : SourceData D)
    (N : ℕ) (ell : Fin N → ℝ) (hell : ∀ j, 0 < ell j)
    (hinj : Function.Injective ell)
    (t rmin ellMin allowance : ℝ) (ht : 0 < t) (ht1 : t ≤ 1)
    (P : RetunedDetectorScales t N rmin ellMin allowance)
    (hfine : ∀ j, ell j ≤ plainMesh t / 200)
    (cB kB cH kH : ℝ) (hcB : 0 < cB) (hkB : 0 < kB)
    (hcH : 0 < cH) (hkH : 0 < kH)
    (hbeta : (51 / 100 : ℝ) ≤ HeckeZeroSupremum.beta)
    (hceiling : HeckeZeroSupremum.beta ≤ 7 / 8) :
    ∃ τ : ℝ, 0 < τ ∧ τ < (1 / 200 : ℝ) / 2 ∧
      4 * τ < (1 / 200 : ℝ) * P.cost ∧ τ < t ∧
      2 * τ ≤ t ∧ τ * (2 + 4 * P.eps) < t ∧
      ∀ η : Character, ∃ C : ℝ, 0 < C ∧ ∀ᶠ Z : ℝ in atTop,
        1 < Z ∧ ∀ rows : Finset FreeRow,
        (∀ u ∈ rows, Z ^ (1 / 100 : ℝ) ≤ rowNorm u) →
        ∀ d : ℝ, (1 / 200 : ℝ) ≤ d →
        ∀ a dmax slotMesh binWidth : ℝ, ∀ i : ℕ, ∀ z : ℂ,
        z.re = 17 / 50 → |z.im| ≤ Z ^ (2 * τ) →
        SourceMomentsAt F.modulus ⊤ le_top F.S F.exclusions.prime η rows ell
          (fun _ y => (F.w y : ℂ)) Z d a P.ε τ dmax 2 slotMesh binWidth i z 0
          (if 2 * a - 1 ≤ 5 / 6 then cB else cH)
          (if 2 * a - 1 ≤ 5 / 6 then kB else kH)
          (C * Z ^ t) (Z ^ (2 * τ)) t := by
  obtain ⟨J, hmoment⟩ := RH.Transport.PhysicalHigh.actual_source_moments_from_inputs F N ell
    hell hinj P.ε t P.epsilon_small ht ht1 hfine cB kB cH kH hcB hkB hcH hkH
    (RH.Transport.PhysicalHigh.actual_plain_inputs F N t ht hbeta hceiling)
  obtain ⟨τ, hτ, hτd, hτc, hτt, hτJ, hτeps⟩ :=
    P.height_choice (J : ℝ) (Nat.cast_nonneg J)
  have hτ2 : 2 * τ ≤ t := by nlinarith [Nat.cast_nonneg (α := ℝ) J]
  refine ⟨τ, hτ, hτd, hτc, hτt, hτ2, hτeps, ?_⟩
  intro η
  obtain ⟨C, hC, hb⟩ := hmoment η
  refine ⟨C * 2 ^ (J : ℝ), by positivity, ?_⟩
  filter_upwards [hb, eventually_ge_atTop (1 : ℝ)] with Z hb hZ
  refine ⟨hb.1, ?_⟩
  intro rows hrows d hd a dmax slotMesh binWidth i z hz hzh
  have hZ0 : 0 ≤ Z := zero_le_one.trans hZ
  have hconstant : C * (1 + Z ^ (2 * τ)) ^ J ≤
      (C * 2 ^ (J : ℝ)) * Z ^ t := by
    simpa only [Real.rpow_natCast] using
      polynomial_height_absorption C Z τ (J : ℝ) t hC.le hZ hτ.le
        (Nat.cast_nonneg J) hτJ
  have hraw := hb.2 (Z ^ (2 * τ)) (Real.rpow_nonneg hZ0 _) rows hrows d hd
    a τ dmax slotMesh binWidth i z hz hzh
  exact sourceMomentsAt_mono_constant F.modulus ⊤ le_top F.S F.exclusions.prime η
    rows ell (fun _ y => (F.w y : ℂ)) Z d a P.ε τ dmax 2 slotMesh binWidth i z 0
    _ _ (C * (1 + Z ^ (2 * τ)) ^ J) ((C * 2 ^ (J : ℝ)) * Z ^ t)
    (Z ^ (2 * τ)) t hZ0 hconstant hraw
end RH.Transport.PhysicalHigh.DataMoments
theorem _root_.UniformRecordAtCandidate.N489a06e785114ca98c3821d6d6e22dfe {Δ : ℝ} {seed : Parameters.HighData Δ} (F : SourceData seed)
    {Kmin : ℕ} {allowance : ℝ} (D : RetunedData Kmin allowance)
    (counts : CountParameters F.modulus ⊤ retunedReservedLoss)
    (hbeta : (51/100:ℝ)≤HeckeZeroSupremum.beta)
    (hceiling : HeckeZeroSupremum.beta≤7/8) :
    ∃τ : ℝ,0<τ ∧ τ<(1/200:ℝ)/2 ∧ 4*τ<(1/200:ℝ)*D.P.cost ∧
      τ<retunedReservedLoss ∧ 2*τ≤retunedReservedLoss ∧ τ*(2+4*D.P.eps)<retunedReservedLoss ∧
      ∀η : Character,∃C : ℝ,0<C ∧ ∀ᶠZ : ℝ in atTop,
        1<Z ∧ RetunedSourceMomentBound F D counts η Z τ (C*Z^retunedReservedLoss) (Z^(2*τ)) := by
  exact RH.Transport.PhysicalHigh.DataMoments.actual_chosen_moments F D.K D.ell D.slots_pos
    D.slots_injective retunedReservedLoss D.rmin D.ellMin allowance (by norm_num [retunedReservedLoss]) (by norm_num [retunedReservedLoss])
    D.P D.slots_fine counts.cB counts.kB counts.cH counts.kH
    counts.cB_pos counts.kB_pos counts.cH_pos counts.kH_pos hbeta hceiling
end
end

-- RH.Transport.dataProbe_low
section
set_option autoImplicit false
open RH RH.Transport
open scoped Classical BigOperators ContDiff
open Filter Asymptotics
open OAI OAI.SevenEighths
open HeckeFamily ProbePhysical ProbeFinalAssembly
open ProbeRaySlots PrincipalSignalComparison PrincipalMellinResidues ProbePrincipalResidueActual
noncomputable section
namespace RH.Transport.DataProbeLow
private theorem tuned_total_pos : 0 < RetunedCandidate.ell := by
  norm_num [RetunedCandidate.ell, Geometry.ell, RetunedCandidate.p]
private theorem tuned_total_le : RetunedCandidate.ell ≤ 1/5 := by
  norm_num [RetunedCandidate.ell, Geometry.ell, RetunedCandidate.p]
private theorem tuned_width_sum : RetunedCandidate.lx + RetunedCandidate.ly = 1 - RetunedCandidate.ell := by
  simp only [RetunedCandidate.lx, RetunedCandidate.ly, RetunedCandidate.lxAt, RetunedCandidate.lyAt]
  ring
private theorem tuned_xy_lt : RetunedCandidate.lx < RetunedCandidate.ly := by
  have hb : (0:ℝ) < RetunedCandidate.b := by norm_num [RetunedCandidate.b]
  simp only [RetunedCandidate.lx, RetunedCandidate.ly, RetunedCandidate.lxAt, RetunedCandidate.lyAt]
  linarith
private theorem tuned_source_growth :
    RetunedCandidate.ell < 2*RetunedCandidate.lx-RetunedCandidate.ly := by
  norm_num [RetunedCandidate.lx, RetunedCandidate.ly, RetunedCandidate.lxAt, RetunedCandidate.lyAt,
    RetunedCandidate.b, RetunedCandidate.ell, Geometry.ell, RetunedCandidate.p]
private theorem tuned_low_power :
    RetunedCandidate.lx/2+(RetunedCandidate.ly-RetunedCandidate.lx)/12 =
      RetunedCandidate.signal RetunedCandidate.B := by
  simp only [RetunedCandidate.signal, RetunedCandidate.signalAt, RetunedCandidate.B,
    RetunedCandidate.boundaryAt, RetunedCandidate.lx, RetunedCandidate.ly, RetunedCandidate.lxAt,
    RetunedCandidate.lyAt, RetunedCandidate.hAt]
  ring
private lemma isBigO_rpow_of_eventual_norm_bound (f : ℝ→ℂ) (r : ℝ)
    (h : ∃C : ℝ,0<C ∧ ∀ᶠZ : ℝ in atTop,‖f Z‖≤C*Z^r) :
    f=O[atTop](fun Z : ℝ=>Z^r) := by
  obtain ⟨C,hC,hb⟩ := h
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [hb,eventually_ge_atTop (0:ℝ)] with Z hb hZ
  simpa only [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hZ r)] using hb
private theorem tunedNormalizedProbe_low {K : ℕ}
    (M : Ideal HeckeFamily.O) [NeZero M] [Finite (HeckeFamily.O ⧸ M)]
    (H : Subgroup (HeckeFamily.O ⧸ M)ˣ) (hH : RayOrthogonality.globalUnits M≤H)
    (S : Finset (Ideal HeckeFamily.O)) (hS : SourceExclusions S) (hmax : ∀P∈S,P.IsMaximal)
    (a b B loss : ℝ) (ha : 0<a) (hab : a≤b) (hloss : 0<loss)
    (ell : Fin K→ℝ) (hell : ∀j,0<ell j) (hinj : Function.Injective ell)
    (hsum : ∑j,ell j=RetunedCandidate.ell)
    (W : Fin K→ℝ→ℝ) (hW : ∀j,ContDiff ℝ ∞ (W j)) (hcompact : ∀j,HasCompactSupport (W j))
    (hsupp : ∀j,Function.support (W j)⊆Set.Ioo a b)
    (hWB : ∀j y,0≤W j y ∧ W j y≤B) (hne : ∀j,W j≠0)
    (W0 W1 : SchwartzMap ℝ ℂ) (a0 b0 a1 b1 : ℝ) (ha0 : 0<a0) (ha1 : 0<a1)
    (hW0 : Function.support W0⊆Set.Icc a0 b0) (hW1 : Function.support W1⊆Set.Icc a1 b1)
    (hr0 : ∀y,(W0 y).im=0) (hr1 : ∀y,(W1 y).im=0)
    (hp0 : ∀y,0≤(W0 y).re) (hp1 : ∀y,0≤(W1 y).re) (hn0 : W0≠0) (hn1 : W1≠0) :
    letI : NeZero (∏P∈S,P) := ⟨fixedPrimeProduct_ne_zero S hS.prime⟩
    ∀η : Character,PhysicalLow.retunedNormalizedProbe M H S hmax ell a b W W0 W1 η
      =O[atTop](fun Z : ℝ=>Z^(RetunedCandidate.signal RetunedCandidate.B+loss)) := by
  let : NeZero (∏P∈S,P) := ⟨fixedPrimeProduct_ne_zero S hS.prime⟩
  let WC : Fin K→ℝ→ℂ := fun j y=>(W j y:ℂ)
  have hWC (j : Fin K) : Function.support (WC j)⊆Set.Icc a b := by
    intro y hy
    apply Set.Ioo_subset_Icc_self (hsupp j _)
    intro hz
    exact hy (by dsimp [WC];rw [hz];simp)
  have hWCB (j : Fin K) (y : ℝ) : ‖WC j y‖≤B := by
    simpa only [WC,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hWB j y).1] using (hWB j y).2
  have hW1' : Function.support W1⊆Set.Icc a1 (max b1 (a1+1)) := by
    intro y hy
    exact ⟨(hW1 hy).1,(hW1 hy).2.trans (le_max_left _ _)⟩
  have hab1 : a1 < max b1 (a1+1) := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  obtain ⟨Cn,hCn,hnorm⟩ := RH.Transport.PhysicalHigh.actual_ray_normalizer_inverse M H hH S hS
    a b ha hab RetunedCandidate.ell ell hell hsum W hW hcompact hsupp (fun j y=>(hWB j y).1) hne
    W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1 hr0 hr1 hp0 hp1 hn0 hn1 (loss/2) (by positivity)
  intro η
  obtain ⟨Cp,hCp,hprobe⟩ :=
    OAI.SevenEighths.ProbePhysical.transport_original_ray_compensatedPhysicalProbe_low_loss
      RetunedCandidate.ell RetunedCandidate.lx RetunedCandidate.ly tuned_total_pos.le tuned_total_le
      tuned_width_sum tuned_xy_lt tuned_source_growth S hS hmax ell (fun j=>(hell j).le) hinj
      hsum.le (RayQuotient.identityClass M H) a b B (loss/2) ha hab (by positivity) WC hWC hWCB
      W0 W1 a0 b0 a1 (max b1 (a1+1))
      (SchwartzMap.seminorm ℝ 0 0 W0) (SchwartzMap.seminorm ℝ 0 0 W1)
      ha0 ha1 hab1 (by positivity) (by positivity) hW0 hW1' (W0.smooth (⊤ : ℕ∞))
      (W1.smooth (⊤ : ℕ∞))
      (SchwartzMap.norm_le_seminorm ℝ W0) (SchwartzMap.norm_le_seminorm ℝ W1) η
  rw [tuned_low_power] at hprobe
  apply isBigO_rpow_of_eventual_norm_bound
  refine ⟨Cp*Cn,by positivity,?_⟩
  filter_upwards [hprobe,hnorm,eventually_gt_atTop (0:ℝ)] with Z hp hn hZ
  dsimp only at hn
  dsimp only [PhysicalLow.retunedNormalizedProbe]
  rw [div_eq_mul_inv,norm_mul]
  calc
    _≤(Cp*Z^(RetunedCandidate.signal RetunedCandidate.B+loss/2))*(Cn*Z^(loss/2)) :=
      mul_le_mul hp hn.2 (norm_nonneg _) (by positivity)
    _=(Cp*Cn)*Z^(RetunedCandidate.signal RetunedCandidate.B+loss) := by
      rw [mul_mul_mul_comm,←Real.rpow_add hZ]
      congr 2
      ring
end RH.Transport.DataProbeLow
theorem _root_.UniformRecordAtCandidate.N810167f20e5d4cd78b88a29df7436934 {Δ : ℝ} {seed : Parameters.HighData Δ} (F : SourceData seed)
    {Kmin : ℕ} {allowance : ℝ} (D : PhysicalHigh.RetunedData Kmin allowance)
    (loss : ℝ) (hloss : 0<loss) (η : Character) :
    retunedDataProbe F D η=O[atTop](fun Z : ℝ=>Z^(RetunedCandidate.signal RetunedCandidate.B+loss)) := by
  exact RH.Transport.DataProbeLow.tunedNormalizedProbe_low F.modulus ⊤ le_top
    F.S F.exclusions F.maximal 1 2 1 loss (by norm_num) (by norm_num) hloss
    D.ell D.slots_pos D.slots_injective D.slots_sum (fun _=>F.w)
    (fun _=>F.smooth) (fun _=>F.compact) (fun _=>F.support)
    (fun _=>F.bounded) (fun _=>F.nonzero) F.W F.W 1 2 1 2
    (by norm_num) (by norm_num) F.complex_support F.complex_support
    F.real F.real F.nonnegative F.nonnegative F.complex_nonzero F.complex_nonzero η
end
end

-- RH.Transport.actual_uniform_common_probe
section
private theorem RH.Transport.RetunedCandidate.signal_intercept_value : type_of% @UniformRecordAtCandidate.N5e03efda2bf049aa819c33134fe48367 := @UniformRecordAtCandidate.N5e03efda2bf049aa819c33134fe48367
private theorem RH.Transport.PhysicalHigh.exists_tuned_data : type_of% @UniformRecordAtCandidate.N551ffb0cae154f03b743c08c9bd3de8c := @UniformRecordAtCandidate.N551ffb0cae154f03b743c08c9bd3de8c
private theorem RH.Transport.PhysicalHigh.data_chosen_moments : type_of% @UniformRecordAtCandidate.N489a06e785114ca98c3821d6d6e22dfe := @UniformRecordAtCandidate.N489a06e785114ca98c3821d6d6e22dfe
private theorem RH.Transport.dataProbe_low : type_of% @UniformRecordAtCandidate.N810167f20e5d4cd78b88a29df7436934 := @UniformRecordAtCandidate.N810167f20e5d4cd78b88a29df7436934
open OAI.SevenEighths
set_option autoImplicit false
namespace RH.Transport.CommonProbeAssembly
noncomputable section
open scoped Classical
open Filter Asymptotics
open OAI OAI.SevenEighths
open HeckeFamily ProbePhysical ProbeFinalAssembly PrincipalSignalComparison
private lemma tuned_signal_add_shift (s : ℝ) :
    RetunedCandidate.signal s = s + RetunedCandidate.signal 0 := by
  rw [RetunedCandidate.signal_intercept_value s, RetunedCandidate.signal_intercept_value 0]
  ring
private lemma isBigO_rpow_of_eventual_norm_bound (f : ℝ → ℂ) (r : ℝ)
    (h : ∃ C : ℝ, 0 < C ∧ ∀ᶠ Z : ℝ in atTop, ‖f Z‖ ≤ C * Z ^ r) :
    f =O[atTop] (fun Z : ℝ => Z ^ r) := by
  obtain ⟨C, _, hb⟩ := h
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [hb, eventually_ge_atTop (0 : ℝ)] with Z hb hZ
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hZ r)] using hb
private theorem actual_uniform_common_probe
    (hceiling : HeckeZeroSupremum.beta ≤ 7 / 8) :
    PhysicalAnalytic.UniformCommonProbe RetunedCandidate.B (RetunedCandidate.signal 0) := by
  intro hβ
  obtain ⟨D⟩ := PhysicalHigh.exists_tuned_data 0 1 (by norm_num)
  obtain ⟨seed, F, _, hfirst⟩ :=
    PhysicalHigh.exists_tuned_source_data D.P.e D.P.e_pos ∅ (by simp)
  have hloss : 0 < PhysicalHigh.retunedReservedLoss := by norm_num
  obtain ⟨counts⟩ :=
    PhysicalHigh.exists_tuned_count_parameters F PhysicalHigh.retunedReservedLoss hloss
  have hβ51 : (51 / 100 : ℝ) ≤ HeckeZeroSupremum.beta := by
    have hB := RetunedCandidate.boundary_value
    linarith
  obtain ⟨τ, hτ, hτd, hτcost, hτt, hτ2, hτeps, hsource⟩ :=
    PhysicalHigh.data_chosen_moments F D counts hβ51 hceiling
  obtain ⟨C, hC, hhigh⟩ := PhysicalHigh.fixed_high_bound_at_08749570697994 hβ hceiling D F hfirst counts τ
    hτ hτd hτcost hτt hτ2 hτeps
  let ω := (HeckeZeroSupremum.beta - RetunedCandidate.B) / 2
  have hω : 0 < ω := by dsimp [ω]; linarith
  have hωgap : ω < HeckeZeroSupremum.beta - RetunedCandidate.B := by dsimp [ω]; linarith
  refine ⟨ω, D.P.sigma, hω, hωgap, D.P.sigma_pos, ?_⟩
  intro η _hprimitive
  obtain ⟨hmask, hH, hHbound⟩ := PhysicalAnalytic.actual_source_analytic_transported
    RetunedCandidate.p RetunedCandidate.p_lt_one_thousandth F.S F.exclusions η
  rw [← RetunedCandidate.boundary_eq_geometry] at hH hHbound
  refine ⟨η.excludePrimes F.S F.exclusions.prime, sourceCorrection η F.S,
    retunedDataProbe F D η, hmask, hH, hHbound, ?_, ?_⟩
  · simpa only [tuned_signal_add_shift RetunedCandidate.B] using dataProbe_low F D ω hω η
  · obtain ⟨Ct, hCt, hbound⟩ := hhigh η
    obtain ⟨Cm, hCm, hmoment⟩ := hsource η
    apply isBigO_rpow_of_eventual_norm_bound
    refine ⟨Ct + C * Cm * (η.modulus.absNorm : ℝ) ^ (2 * D.P.eps), by positivity, ?_⟩
    filter_upwards [hbound, hmoment] with Z hb hm
    simpa only [tuned_signal_add_shift HeckeZeroSupremum.beta] using hb Cm hCm.le hm.2
end
end RH.Transport.CommonProbeAssembly
theorem _root_.UniformRecordAtCandidate.N67e0b024f5d74613ae5fdd84ab7a62d4
    (hceiling : OAI.SevenEighths.HeckeZeroSupremum.beta ≤ 7 / 8) :
    RH.Transport.PhysicalAnalytic.UniformCommonProbe
      (4374785348997 / 5000000000000) (-2147607 / 3125000) := by
  have h := RH.Transport.CommonProbeAssembly.actual_uniform_common_probe hceiling
  have hB : RH.Transport.RetunedCandidate.B = 4374785348997 / 5000000000000 :=
    RH.Transport.RetunedCandidate.boundary_value
  have hc : RH.Transport.RetunedCandidate.signal 0 = -2147607 / 3125000 := by
    rw [RH.Transport.RetunedCandidate.signal_intercept_value 0]
    norm_num
  rwa [hB, hc] at h
end

-- RH.Transport.improved_hecke_boundary
section
private theorem RH.Transport.actual_uniform_common_probe : type_of% @UniformRecordAtCandidate.N67e0b024f5d74613ae5fdd84ab7a62d4 := @UniformRecordAtCandidate.N67e0b024f5d74613ae5fdd84ab7a62d4
open OAI.SevenEighths
theorem _root_.UniformRecordAtCandidate.Nbc9c25eb535a45ec9a8ef6cc60f85810 :
    HeckeZeroSupremum.beta ≤ (4374785348997 / 5000000000000 : ℝ) :=
  RH.Transport.PhysicalAnalytic.hecke_beta_le_boundary (by norm_num) (by norm_num)
    (RH.Transport.actual_uniform_common_probe RH.Transport.original_hecke_boundary)
end

-- RH.Transport.hecke_nonvanishing
section
private theorem RH.Transport.improved_hecke_boundary : type_of% @UniformRecordAtCandidate.Nbc9c25eb535a45ec9a8ef6cc60f85810 := @UniformRecordAtCandidate.Nbc9c25eb535a45ec9a8ef6cc60f85810
open OAI.SevenEighths
theorem _root_.UniformRecordAtCandidate.Nf22369c4e4f34220845d680f0c43a966
    (χ : HeckeFamily.Character) (s : ℂ)
    (hs : (4374785348997 / 5000000000000 : ℝ) < s.re)
    (hpole : s ≠ 1 ∨ χ.residue ≠ 1) :
    HeckeFamily.LFunction χ s ≠ 0 := by
  by_contra hnonzero
  have hz : HeckeFamily.LFunction χ s = 0 := hnonzero
  have hBpos : (0 : ℝ) < (4374785348997 / 5000000000000 : ℝ) := by norm_num
  have hspos : 0 < s.re := lt_trans hBpos hs
  have hzero : s.re ∈ HeckeZeroSupremum.zeroRealParts :=
    ⟨χ, s, hspos, hpole, hz, rfl⟩
  have hmem : s.re ∈ HeckeZeroSupremum.zeroSetWithSentinel := by
    change s.re ∈ insert (1 / 2) HeckeZeroSupremum.zeroRealParts
    exact Set.mem_insert_of_mem _ hzero
  have hbdd : BddAbove HeckeZeroSupremum.zeroSetWithSentinel := by
    refine ⟨1, ?_⟩
    intro x hx
    change x ∈ insert (1 / 2) HeckeZeroSupremum.zeroRealParts at hx
    rcases Set.mem_insert_iff.mp hx with hhalf | hzero'
    · rw [hhalf]
      norm_num
    · rcases hzero' with ⟨χ', s', hpos', hpole', hz', rfl⟩
      by_contra hle
      have hgt : 1 < s'.re := lt_of_not_ge hle
      have hnonzero' := HeckeFamily.LFunction_ne_zero_of_one_le_re χ'
        (le_of_lt hgt) hpole'
      exact hnonzero' hz'
  have hsSup : s.re ≤ sSup HeckeZeroSupremum.zeroSetWithSentinel :=
    le_csSup hbdd hmem
  have hsBound : s.re ≤ (4374785348997 / 5000000000000 : ℝ) := by
    calc
      s.re ≤ HeckeZeroSupremum.beta := by
        simpa [HeckeZeroSupremum.beta] using hsSup
      _ ≤ (4374785348997 / 5000000000000 : ℝ) :=
        RH.Transport.improved_hecke_boundary
  exact (not_lt_of_ge hsBound) hs
end

-- TowardsGRH_LW56e2_b83dbbd.dirichlet_zero_free_bound
section
private theorem RH.Transport.hecke_nonvanishing : type_of% @UniformRecordAtCandidate.Nf22369c4e4f34220845d680f0c43a966 := @UniformRecordAtCandidate.Nf22369c4e4f34220845d680f0c43a966
open scoped DirichletCharacter
theorem _root_.UniformRecordAtCandidate.N3a8f3264d5ab422c8e4fa2c0e27d6918
    {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : (0.8749570697994 : ℝ) < s.re)
    (hpole : ¬ (χ = 1 ∧ s = 1)) :
    DirichletCharacter.LFunction χ s ≠ 0 := by
  have hboundary : (0.8749570697994 : ℝ) = (4374785348997 / 5000000000000 : ℝ) := by
    norm_num
  have hs' : (4374785348997 / 5000000000000 : ℝ) < s.re := by
    rw [← hboundary]
    exact hs
  have hB0 : 0 ≤ (4374785348997 / 5000000000000 : ℝ) := by norm_num
  have hHecke : ∀ (η : OAI.SevenEighths.HeckeFamily.Character) (z : ℂ),
      (4374785348997 / 5000000000000 : ℝ) < z.re →
      (z ≠ 1 ∨ η.residue ≠ 1) →
      OAI.SevenEighths.HeckeFamily.LFunction η z ≠ 0 := by
    intro η z hz hp
    exact RH.Transport.hecke_nonvanishing η z hz hp
  exact RH.Transport.PhysicalAnalytic.dirichlet_of_hecke_at_boundary
    (B := (4374785348997 / 5000000000000 : ℝ)) hB0 hHecke χ s hs' hpole
end

open scoped DirichletCharacter
theorem solution
    {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : (0.8749570697994 : ℝ) < s.re)
    (hpole : ¬ (χ = 1 ∧ s = 1)) :
    DirichletCharacter.LFunction χ s ≠ 0 := UniformRecordAtCandidate.N3a8f3264d5ab422c8e4fa2c0e27d6918 (q := q) χ (s := s) hs hpole
