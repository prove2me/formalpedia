-- Prove2me | solution 1 for LefebvreVariations.kissing_number_ten_lower
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-29T00:13:25.220179+00:00
-- url     : https://prove2.me/submissions/e3909565-eab7-439b-a1ad-69714a9615a0

import Mathlib
import Definitions.hex_77.hex_0a.Def_KissingNumber
open KissingNumber
open scoped InnerProductSpace

noncomputable def ι {d : ℕ} (N : ℕ) (v : Fin d → ℤ) : Ambient d :=
  (Real.sqrt N)⁻¹ • (WithLp.toLp 2 (fun i => (v i : ℝ)))

lemma ι_inner {d : ℕ} (N : ℕ) (hN : 0 < N) (v w : Fin d → ℤ) :
    ⟪ι N v, ι N w⟫_ℝ = ((∑ i, v i * w i : ℤ) : ℝ) / N := by
  have hs : (Real.sqrt N)⁻¹ * (Real.sqrt N)⁻¹ = (N : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg N)]
  simp only [ι, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.smul_apply, smul_eq_mul]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [div_eq_mul_inv, ← hs]; ring

lemma ι_norm {d : ℕ} (N : ℕ) (hN : 0 < N) (v : Fin d → ℤ) (hv : ∑ i, v i * v i = N) :
    ‖ι N v‖ = 1 := by
  have h := ι_inner N hN v v
  rw [hv, real_inner_self_eq_norm_sq] at h
  push_cast at h
  rw [div_self (by exact_mod_cast hN.ne')] at h
  have := norm_nonneg (ι N v)
  nlinarith [sq_nonneg (‖ι N v‖ - 1)]

lemma ι_inj {d : ℕ} (N : ℕ) (hN : 0 < N) : Function.Injective (ι (d := d) N) := by
  intro v w h
  have hc : (Real.sqrt N)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr (by exact_mod_cast hN))
  simp only [ι] at h
  have h2 := smul_right_injective _ hc h
  funext i
  have := congrArg (fun x : Ambient d => x i) h2
  simp at this
  exact_mod_cast this

theorem kiss_of (d N : ℕ) (hN : 0 < N) (S : List (Fin d → ℤ))
    (hnorm : ∀ v ∈ S, ∑ i, v i * v i = N)
    (hinner : ∀ v ∈ S, ∀ w ∈ S, v ≠ w → 2 * ∑ i, v i * w i ≤ N)
    (hnodup : S.Nodup) : (S.length : ℕ∞) ≤ kissingNumber d := by
  classical
  let C : KissingConfig d :=
    { points := (S.map (ι N)).toFinset
      unit_norm := by
        intro x hx
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
        exact ι_norm N hN v (hnorm v hv)
      inner_le := by
        intro x hx y hy hxy
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
        rw [ι_inner N hN, div_le_iff₀ (by exact_mod_cast hN)]
        have := hinner v hv w hw (fun h => hxy (by rw [h]))
        have : (2 : ℝ) * ((∑ i, v i * w i : ℤ) : ℝ) ≤ N := by exact_mod_cast this
        linarith }
  have hcard : C.points.card = S.length := by
    show (S.map (ι N)).toFinset.card = S.length
    rw [List.toFinset_card_of_nodup (hnodup.map (ι_inj N hN)), List.length_map]
  rw [← hcard]
  exact le_iSup (fun C : KissingConfig d => (C.points.card : ℕ∞)) C


def CL : List ℕ := [4882814, 4882810, 4882822, 4882802, 4882862, 4882762, 4883062, 4882562, 4884062, 4881562, 4889062, 4876562, 4914062, 4851562, 5039062, 4726562, 5664062, 4101562, 8789062, 976562, 4882968, 4882966, 4882958, 4882956, 4882918, 4882916, 4882908, 4882906, 4882718, 4882716, 4882708, 4882706, 4882668, 4882666, 4882658, 4882656, 4886568, 4886566, 4886558, 4886556, 4885318, 4885316, 4885308, 4885306, 4880318, 4880316, 4880308, 4880306, 4879068, 4879066, 4879058, 4879056, 4976568, 4976566, 4976558, 4976556, 4945318, 4945316, 4945308, 4945306, 4820318, 4820316, 4820308, 4820306, 4789068, 4789066, 4789058, 4789056, 7226568, 7226566, 7226558, 7226556, 6445318, 6445316, 6445308, 6445306, 3320318, 3320316, 3320308, 3320306, 2539068, 2539066, 2539058, 2539056, 4899088, 4899086, 4899038, 4899036, 4897838, 4897836, 4897788, 4897786, 4867838, 4867836, 4867788, 4867786, 4866588, 4866586, 4866538, 4866536, 5276588, 5276586, 5276538, 5276536, 5270338, 5270336, 5270288, 5270286, 4495338, 4495336, 4495288, 4495286, 4489088, 4489086, 4489038, 4489036, 6914088, 6914086, 6914038, 6914036, 6757838, 6757836, 6757788, 6757786, 3007838, 3007836, 3007788, 3007786, 2851588, 2851586, 2851538, 2851536, 6836688, 6836686, 6836438, 6836436, 6835438, 6835436, 6835188, 6835186, 2930438, 2930436, 2930188, 2930186, 2929188, 2929186, 2928938, 2928936, 4964188, 4964186, 4963938, 4963936, 4957938, 4957936, 4957688, 4957686, 4807938, 4807936, 4807688, 4807686, 4801688, 4801686, 4801438, 4801436, 5289188, 5289186, 5288938, 5288936, 5257938, 5257936, 5257688, 5257686, 4507938, 4507936, 4507688, 4507686, 4476688, 4476686, 4476438, 4476436, 5352188, 5352186, 5350938, 5350936, 5195938, 5195936, 5194688, 5194686, 4570938, 4570936, 4569688, 4569686, 4414688, 4414686, 4413438, 4413436, 6854688, 6854686, 6848438, 6848436, 6823438, 6823436, 6817188, 6817186, 2948438, 2948436, 2942188, 2942186, 2917188, 2917186, 2910938, 2910936, 4961592, 4961582, 4961542, 4961532, 4960342, 4960332, 4960292, 4960282, 4805342, 4805332, 4805292, 4805282, 4804092, 4804082, 4804042, 4804032, 6839092, 6839082, 6839042, 6839032, 6832842, 6832832, 6832792, 6832782, 2932842, 2932832, 2932792, 2932782, 2926592, 2926582, 2926542, 2926532, 5289092, 5289082, 5289042, 5289032, 5257842, 5257832, 5257792, 5257782, 4507842, 4507832, 4507792, 4507782, 4476592, 4476582, 4476542, 4476532, 5274192, 5274182, 5273942, 5273932, 5272942, 5272932, 5272692, 5272682, 4492942, 4492932, 4492692, 4492682, 4491692, 4491682, 4491442, 4491432, 4901692, 4901682, 4901442, 4901432, 4895442, 4895432, 4895192, 4895182, 4870442, 4870432, 4870192, 4870182, 4864192, 4864182, 4863942, 4863932, 6914192, 6914182, 6913942, 6913932, 6757942, 6757932, 6757692, 6757682, 3007942, 3007932, 3007692, 3007682, 2851692, 2851682, 2851442, 2851432, 6852192, 6852182, 6850942, 6850932, 6820942, 6820932, 6819692, 6819682, 2945942, 2945932, 2944692, 2944682, 2914692, 2914682, 2913442, 2913432, 5354692, 5354682, 5348442, 5348432, 5198442, 5198432, 5192192, 5192182, 4573442, 4573432, 4567192, 4567182, 4417192, 4417182, 4410942, 4410932, 4886712, 4886662, 4886462, 4886412, 4885462, 4885412, 4885212, 4885162, 4880462, 4880412, 4880212, 4880162, 4879212, 4879162, 4878962, 4878912, 6851712, 6851662, 6851462, 6851412, 6820462, 6820412, 6820212, 6820162, 2945462, 2945412, 2945212, 2945162, 2914212, 2914162, 2913962, 2913912, 5351712, 5351662, 5351462, 5351412, 5195462, 5195412, 5195212, 5195162, 4570462, 4570412, 4570212, 4570162, 4414212, 4414162, 4413962, 4413912, 7227212, 7227162, 7225962, 7225912, 6445962, 6445912, 6444712, 6444662, 3320962, 3320912, 3319712, 3319662, 2539712, 2539662, 2538462, 2538412, 4979712, 4979662, 4973462, 4973412, 4948462, 4948412, 4942212, 4942162, 4823462, 4823412, 4817212, 4817162, 4792212, 4792162, 4785962, 4785912, 4977312, 4977062, 4976062, 4975812, 4946062, 4945812, 4944812, 4944562, 4821062, 4820812, 4819812, 4819562, 4789812, 4789562, 4788562, 4788312, 7229812, 7229562, 7223562, 7223312, 6448562, 6448312, 6442312, 6442062, 3323562, 3323312, 3317312, 3317062, 2542312, 2542062, 2536062, 2535812, 5292812, 5291562, 5286562, 5285312, 5261562, 5260312, 5255312, 5254062, 4511562, 4510312, 4505312, 4504062, 4480312, 4479062, 4474062, 4472812, 6917812, 6916562, 6911562, 6910312, 6761562, 6760312, 6755312, 6754062, 3011562, 3010312, 3005312, 3004062, 2855312, 2854062, 2849062, 2847812, 7320312, 7289062, 7164062, 7132812, 6539062, 6507812, 6382812, 6351562, 3414062, 3382812, 3257812, 3226562, 2632812, 2601562, 2476562, 2445312]

def dg (c k : ℕ) : ℕ := c / 5 ^ k % 5

def toF (c : ℕ) : Fin 10 → ℤ := fun k => (dg c k.val : ℤ) - 2

def natCheck (a b : ℕ) : Bool := decide (2 * (dg a 0 * dg b 0 + dg a 1 * dg b 1 + dg a 2 * dg b 2 + dg a 3 * dg b 3 + dg a 4 * dg b 4 + dg a 5 * dg b 5 + dg a 6 * dg b 6 + dg a 7 * dg b 7 + dg a 8 * dg b 8 + dg a 9 * dg b 9) + 80 ≤ 4 + 4 * (dg a 0 + dg a 1 + dg a 2 + dg a 3 + dg a 4 + dg a 5 + dg a 6 + dg a 7 + dg a 8 + dg a 9) + 4 * (dg b 0 + dg b 1 + dg b 2 + dg b 3 + dg b 4 + dg b 5 + dg b 6 + dg b 7 + dg b 8 + dg b 9))

def dotD (v w : Fin 10 → ℤ) : ℤ := v 9 * w 9 + v 0 * w 0 + v 1 * w 1 + v 2 * w 2 + v 3 * w 3 + v 4 * w 4 + v 5 * w 5 + v 6 * w 6 + v 7 * w 7 + v 8 * w 8

lemma dotD_eq (v w : Fin 10 → ℤ) : dotD v w = ∑ i, v i * w i := by
  simp [dotD, Fin.sum_univ_succ]; ring

def pairOK : List (Fin 10 → ℤ) → Bool
  | [] => true
  | a :: r => r.all (fun b => decide (2 * dotD a b ≤ 4)) && pairOK r

lemma pairOK_spec : ∀ l, pairOK l = true → l.Pairwise (fun a b => 2 * dotD a b ≤ 4) := by
  intro l
  induction l with
  | nil => intro _; exact List.Pairwise.nil
  | cons a r ih =>
    intro h
    simp only [pairOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    exact List.Pairwise.cons h.1 (ih h.2)

def CF : List (Fin 10 → ℤ) := CL.map toF

def pairN : List ℕ → Bool
  | [] => true
  | a :: r => r.all (fun b => natCheck a b) && pairN r

lemma pairN_spec : ∀ l, pairN l = true → l.Pairwise (fun a b => natCheck a b = true) := by
  intro l
  induction l with
  | nil => intro _; exact List.Pairwise.nil
  | cons a r ih =>
    intro h
    simp only [pairN, Bool.and_eq_true, List.all_eq_true] at h
    exact List.Pairwise.cons h.1 (ih h.2)

lemma natCheck_spec (a b : ℕ) (h : natCheck a b = true) : 2 * dotD (toF a) (toF b) ≤ 4 := by
  simp only [natCheck, decide_eq_true_eq] at h
  simp only [dotD, toF, show (((0 : Fin 10) : ℕ)) = 0 from rfl, show (((1 : Fin 10) : ℕ)) = 1 from rfl, show (((2 : Fin 10) : ℕ)) = 2 from rfl, show (((3 : Fin 10) : ℕ)) = 3 from rfl, show (((4 : Fin 10) : ℕ)) = 4 from rfl, show (((5 : Fin 10) : ℕ)) = 5 from rfl, show (((6 : Fin 10) : ℕ)) = 6 from rfl, show (((7 : Fin 10) : ℕ)) = 7 from rfl, show (((8 : Fin 10) : ℕ)) = 8 from rfl, show (((9 : Fin 10) : ℕ)) = 9 from rfl]
  have h' : ((2 * (dg a 0 * dg b 0 + dg a 1 * dg b 1 + dg a 2 * dg b 2 + dg a 3 * dg b 3 + dg a 4 * dg b 4 + dg a 5 * dg b 5 + dg a 6 * dg b 6 + dg a 7 * dg b 7 + dg a 8 * dg b 8 + dg a 9 * dg b 9) + 80 : ℕ) : ℤ) ≤ ((4 + 4 * (dg a 0 + dg a 1 + dg a 2 + dg a 3 + dg a 4 + dg a 5 + dg a 6 + dg a 7 + dg a 8 + dg a 9) + 4 * (dg b 0 + dg b 1 + dg b 2 + dg b 3 + dg b 4 + dg b 5 + dg b 6 + dg b 7 + dg b 8 + dg b 9) : ℕ) : ℤ) := by exact_mod_cast h
  push_cast at h'
  linarith

lemma CL_pairs : pairN CL = true := by decide +kernel

lemma CF_pairs' : CF.Pairwise (fun a b => 2 * dotD a b ≤ 4) := by
  unfold CF
  rw [List.pairwise_map]
  exact (pairN_spec CL CL_pairs).imp (fun h => natCheck_spec _ _ h)

lemma CF_len : CF.length = 500 := by decide +kernel
lemma CF_norm : CF.all (fun v => dotD v v == 4) = true := by decide +kernel

theorem solution : (500 : ℕ∞) ≤ kissingNumber 10 := by
  have hp := CF_pairs'
  have hsym : Symmetric (fun a b : Fin 10 → ℤ => 2 * dotD a b ≤ 4) := by
    intro a b h; simp only [dotD] at h ⊢; linarith
  have hnorm : ∀ v ∈ CF, ∑ i, v i * v i = 4 := by
    intro v hv
    have := List.all_eq_true.mp CF_norm v hv
    rw [← dotD_eq]; simpa using this
  have hnodup : CF.Nodup := by
    refine hp.imp_of_mem ?_
    intro a b ha _ hab heq
    subst heq
    have := hnorm a ha
    rw [← dotD_eq] at this
    omega
  haveI : Std.Symm (fun a b : Fin 10 → ℤ => 2 * dotD a b ≤ 4) := ⟨fun a b h => hsym h⟩
  have h := kiss_of 10 4 (by norm_num) CF hnorm (fun v hv w hw hvw => by
    rw [← dotD_eq]; exact hp.forall hv hw hvw) hnodup
  rw [CF_len] at h
  exact_mod_cast h
