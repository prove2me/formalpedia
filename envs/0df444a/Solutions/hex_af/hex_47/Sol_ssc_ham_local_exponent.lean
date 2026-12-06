-- Prove2me | solution 1 for ssc_ham_local_exponent
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:46:31.972588+00:00
-- url     : https://prove2.me/submissions/cb89872a-57cd-4607-91fc-997ad6bbc028

import Definitions.hex_bd.hex_1d.Def_SscTourGeometry
import Definitions.hex_f6.hex_3c.Def_SscHamGrowth
import Theorems.hex_55.hex_2a.Thm_ssc_ham_choose_bound

open Ssc Ssc.HamWindow Ssc.CoverGrowth

private theorem chooseForRanks : TourMetric.ChooseBound := by
  intro a r B rp ra cap
  have base : Real.exp 1*(a:ℝ)/r≤(B:ℝ) := by
    apply (div_le_iff₀ (by exact_mod_cast rp)).2
    have low := mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le (Nat.cast_nonneg a)
    have high : 3*(a:ℝ)≤(r:ℝ)*B := by exact_mod_cast cap
    linarith
  have h := (ssc_ham_choose_bound a r rp ra).trans (pow_le_pow_left₀ (by positivity) base r)
  exact_mod_cast h

attribute [local irreducible] TourQuota.valid TourNative.scale TourPlan.graph TourFields.key

theorem solution {n : ℕ} (E : Arcs (n+1)) (w u : List Bool) (hn : 2≤n+1) (big : 4096≤H (n+1)) :
    cspExponent (TourNative.chosen (TourNative.changeGuess (TourPlan.child (HamOriginal.env E) w) u)).s≤2048*hamExponent (n+1) := by
  let v := n+1
  let h := TourPlan.height v
  let N := TourHierarchy.vertices h
  let G := TourPlan.graph E w
  let k := TourFields.key N h (CoverParameters.groups N) (TourReach.word G) u
  have eqN : TourPlan.size v=N := TourPlan.dimension (by dsimp [v];omega)
  have low : v≤N := eqN ▸ (padded hn).1
  have high : N≤4*v := eqN ▸ (padded hn).2
  have nN : 2≤N := hn.trans low
  have bigN := big.trans (HamGrowth.monoH (by omega : 0<v) low)
  have hp : P v≤P N := Nat.clog_monotone 2 (Nat.add_le_add_right low 1)
  let t := Nat.clog 2 (P N)
  have pow : TourPlan.delta v≤2^(4*t) := by
    unfold TourPlan.delta
    apply max_le (Nat.two_pow_pos _)
    change (P v)^4≤_
    exact (Nat.pow_le_pow_left (hp.trans (Nat.le_pow_clog (by decide : 1<2) _)) 4).trans_eq (by rw [←pow_mul,Nat.mul_comm t 4])
  rw [show HamOriginal.env E=TourPlan.env v (TourReach.word E) from rfl,TourPlan.childEq,TourNative.changeKey]
  change cspExponent (TourNative.chosen k).s≤_
  by_cases valid : TourQuota.valid k=true
  · have info := TourGeometry.scaleBound G (TourPlan.degree E w) pow u chooseForRanks nN bigN valid
    have eq : (TourNative.chosen k).s=TourNative.scale k := by rw [TourNative.chosen,if_pos valid];rfl
    rw [eq]
    exact HamGrowth.child hn big low high info.1 info.2
  · have eq : (TourNative.chosen k).s=2 := by rw [TourNative.chosen,if_neg valid];rfl
    rw [eq]
    have form : cspExponent 2=2 := by simp [cspExponent]
    have large := (HamGrowth.compare hn big).2
    rw [form];linarith
