-- Prove2me | solution 1 for OAI.CriticalHoneycomb.finiteBridgeMassEstimate
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-30T14:02:15.777644+00:00
-- url     : https://prove2.me/submissions/0876e58a-fb19-452e-bbf3-34c039b4ce46

import Theorems.hex_1b.hex_37.Thm_OAI_CriticalStrip_critical_strip_mass
import Definitions.hex_d8.hex_dc.Def_HoneycombBridgeMassSupport

open scoped ENNReal

namespace Q525

open OAI

/-- Forget the sign of the row coordinate. -/
def toStrip (v : CriticalHoneycomb.Center) : CriticalStrip.Triangle := (v.1, v.2.1.toNat, v.2.2)

def ofStrip (v : CriticalStrip.Triangle) : CriticalHoneycomb.Center := (v.1, (v.2.1 : ℤ), v.2.2)

lemma ofStrip_toStrip {v : CriticalHoneycomb.Center} (h : 0 ≤ v.2.1) : ofStrip (toStrip v) = v := by
  obtain ⟨a, b, s⟩ := v
  simp only [ofStrip, toStrip] at *
  simp [Int.toNat_of_nonneg h]

lemma toStrip_ofStrip (v : CriticalStrip.Triangle) : toStrip (ofStrip v) = v := by
  obtain ⟨a, b, s⟩ := v
  simp [ofStrip, toStrip]

lemma adj_ofStrip (v w : CriticalStrip.Triangle) :
    CriticalHoneycomb.Adj (ofStrip v) (ofStrip w) ↔ CriticalStrip.adjacent v w := by
  obtain ⟨a, b, s⟩ := v
  obtain ⟨a', b', s'⟩ := w
  cases s <;> cases s' <;>
    simp [ofStrip, CriticalHoneycomb.Adj, CriticalStrip.adjacent, CriticalStrip.upDownAdjacent] <;>
    omega

lemma map_ofStrip_toStrip {h : ℕ} {p : List CriticalHoneycomb.Center}
    (hp : ∀ v ∈ p, v ∈ CriticalHoneycomb.strip h) : (p.map toStrip).map ofStrip = p := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id p]
  exact List.map_congr_left fun v hv => ofStrip_toStrip (hp v hv).1

/-- The terminal column of a path. -/
def endCol (p : List CriticalHoneycomb.Center) : ℤ := (p.getLast?.map Prod.fst).getD 0

def enc (h : ℕ) (p : CriticalHoneycomb.StrictBridge h) : ℤ × List CriticalStrip.Triangle :=
  (endCol p.val, p.val.map toStrip)

lemma enc_injective (h : ℕ) : Function.Injective (enc h) := by
  intro p q hpq
  have h2 := congrArg (fun x => x.2.map ofStrip) hpq
  simp only [enc] at h2
  rw [map_ofStrip_toStrip p.2.1.2.2, map_ofStrip_toStrip q.2.1.2.2] at h2
  exact Subtype.ext h2

lemma isPath_enc {h : ℕ} (hh : 0 < h) (p : CriticalHoneycomb.StrictBridge h) :
    CriticalStrip.IsPath h (CriticalStrip.down (endCol p.val) (h - 1)) (p.val.map toStrip) := by
  obtain ⟨p, ⟨hnd, hch, hmem⟩, hhead, i, hlast⟩ := p
  have hi : endCol p = i := by simp [endCol, hlast, CriticalHoneycomb.down]
  have hback := map_ofStrip_toStrip hmem
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [hhead, toStrip, CriticalHoneycomb.up, CriticalStrip.up]
  · have : ((h : ℤ) - 1).toNat = h - 1 := by omega
    simp [hi, hlast, toStrip, CriticalHoneycomb.down, CriticalStrip.down, this]
  · apply List.Nodup.of_map ofStrip
    rwa [hback]
  · have : List.IsChain CriticalHoneycomb.Adj ((p.map toStrip).map ofStrip) := by rwa [hback]
    rw [List.isChain_map] at this
    exact this.imp fun a b hab => (adj_ofStrip a b).1 hab
  · intro v hv
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hv
    have := hmem w hw
    simp only [CriticalHoneycomb.strip, Set.mem_setOf_eq] at this
    simp only [toStrip]
    omega

lemma rho_eq : CriticalStrip.rho = CriticalHoneycomb.kappa := by
  have h0 : (0 : ℝ) ≤ 2 + Real.sqrt 2 := by positivity
  unfold CriticalStrip.rho CriticalHoneycomb.kappa
  rw [show (-(1 : ℝ) / 2) = -(1 / 2 : ℝ) by ring, Real.rpow_neg h0, ← Real.sqrt_eq_rpow,
    one_div]

lemma rho_nonneg : 0 ≤ CriticalStrip.rho := by
  unfold CriticalStrip.rho; positivity

lemma bridgeWeight_nonneg (N : ℕ) (k : ℤ) (p : List CriticalStrip.Triangle) :
    0 ≤ CriticalStrip.bridgeWeight N k p := by
  unfold CriticalStrip.bridgeWeight
  split_ifs
  · exact pow_nonneg rho_nonneg _
  · exact le_rfl

lemma mass_eq {h : ℕ} (hh : 0 < h) (hfin : CriticalStrip.StripSumsFinite h) :
    CriticalHoneycomb.bridgeMass h = ENNReal.ofReal (CriticalStrip.bridgeMass h) := by
  obtain ⟨-, hs, -, hsK, -⟩ := hfin
  have h1 : ENNReal.ofReal (CriticalStrip.bridgeMass h) =
      ∑' x : ℤ × List CriticalStrip.Triangle,
        ENNReal.ofReal (CriticalStrip.bridgeWeight h x.1 x.2) := by
    rw [ENNReal.tsum_prod' (f := fun x : ℤ × List CriticalStrip.Triangle =>
      ENNReal.ofReal (CriticalStrip.bridgeWeight h x.1 x.2))]
    unfold CriticalStrip.bridgeMass CriticalStrip.bridgeKernel
    unfold CriticalStrip.bridgeKernel at hsK
    rw [ENNReal.ofReal_tsum_of_nonneg
      (fun k => tsum_nonneg (bridgeWeight_nonneg h k)) hsK]
    exact tsum_congr fun k =>
      ENNReal.ofReal_tsum_of_nonneg (bridgeWeight_nonneg h k) (hs k)
  have hsupp : Function.support (fun x : ℤ × List CriticalStrip.Triangle =>
      ENNReal.ofReal (CriticalStrip.bridgeWeight h x.1 x.2)) ⊆ Set.range (enc h) := by
    rintro ⟨k, q⟩ hx
    have hP : CriticalStrip.IsPath h (CriticalStrip.down k (h - 1)) q := by
      by_contra hc
      apply hx
      simp [CriticalStrip.bridgeWeight, hc]
    obtain ⟨hhead, hlast, hnd, hch, hlt⟩ := hP
    have hback : (q.map ofStrip).map toStrip = q := by
      rw [List.map_map]
      conv_rhs => rw [← List.map_id q]
      exact List.map_congr_left fun v _ => toStrip_ofStrip v
    have hlast' : (q.map ofStrip).getLast? =
        some (CriticalHoneycomb.down k ((h : ℤ) - 1)) := by
      have : (((h - 1 : ℕ)) : ℤ) = (h : ℤ) - 1 := by omega
      rw [List.getLast?_map, hlast]
      simp only [Option.map_some, ofStrip, CriticalStrip.down, CriticalHoneycomb.down, this]
    have htr : CriticalHoneycomb.IsTrace (CriticalHoneycomb.strip h) (q.map ofStrip) := by
      refine ⟨?_, ?_, ?_⟩
      · apply List.Nodup.of_map toStrip
        rwa [hback]
      · rw [List.isChain_map]
        exact hch.imp fun a b hab => (adj_ofStrip a b).2 hab
      · intro v hv
        obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hv
        have := hlt w hw
        simp only [CriticalHoneycomb.strip, Set.mem_setOf_eq, ofStrip]
        omega
    have hhd : (q.map ofStrip).head? = some (CriticalHoneycomb.up 0 0) := by
      rw [List.head?_map, hhead]
      rfl
    refine ⟨⟨q.map ofStrip, htr, hhd, k, hlast'⟩, ?_⟩
    refine Prod.ext ?_ hback
    show endCol (q.map ofStrip) = k
    simp [endCol, hlast', CriticalHoneycomb.down]
  have h2 := (enc_injective h).tsum_eq hsupp
  rw [h1, ← h2]
  unfold CriticalHoneycomb.bridgeMass
  rw [if_neg (by omega)]
  refine tsum_congr fun p => ?_
  have hP := isPath_enc hh p
  simp [CriticalHoneycomb.weight, CriticalStrip.bridgeWeight, enc, hh, hP, rho_eq]

end Q525

open OAI in
theorem solution : OAI.CriticalHoneycomb.FiniteBridgeMassEstimate := by
  obtain ⟨hfin, -, -, -, ⟨lo, hi, hlo, hhi, hcomp⟩, -⟩ :=
    OAI.CriticalStrip.critical_strip_mass
  set t : ℝ := (2 : ℝ) ^ (-(1 : ℝ) / 4) with ht
  have htpos : 0 < t := by positivity
  refine ⟨min 1 lo, max 1 (hi / t), lt_min one_pos hlo, lt_max_of_lt_left one_pos, fun h => ?_⟩
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · have : CriticalHoneycomb.bridgeMass 0 = 1 := by simp [CriticalHoneycomb.bridgeMass]
    rw [this]
    simp [ENNReal.one_le_ofReal]
  have h1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hpos : (0 : ℝ) < (h : ℝ) := by linarith
  obtain ⟨hl, hu⟩ := hcomp h hh
  rw [Q525.mass_eq hh (hfin h hh)]
  have hexp : (-(1 / 4) : ℝ) = -(1 : ℝ) / 4 := by ring
  rw [hexp] at hl hu
  have hneg : (-(1 : ℝ) / 4) ≤ 0 := by norm_num
  have hmono : (1 + (h : ℝ)) ^ (-(1 : ℝ) / 4) ≤ (h : ℝ) ^ (-(1 : ℝ) / 4) :=
    Real.rpow_le_rpow_of_nonpos hpos (by linarith) hneg
  have hdbl : t * (h : ℝ) ^ (-(1 : ℝ) / 4) ≤ (1 + (h : ℝ)) ^ (-(1 : ℝ) / 4) := by
    rw [ht, ← Real.mul_rpow (by norm_num) hpos.le]
    exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) hneg
  have hb : 0 ≤ (1 + (h : ℝ)) ^ (-(1 : ℝ) / 4) := by positivity
  constructor
  · apply ENNReal.ofReal_le_ofReal
    calc min 1 lo * (1 + (h : ℝ)) ^ (-(1 : ℝ) / 4)
        ≤ lo * (h : ℝ) ^ (-(1 : ℝ) / 4) := mul_le_mul (min_le_right _ _) hmono hb hlo.le
      _ ≤ _ := hl
  · apply ENNReal.ofReal_le_ofReal
    refine hu.trans ?_
    calc hi * (h : ℝ) ^ (-(1 : ℝ) / 4)
        = hi / t * (t * (h : ℝ) ^ (-(1 : ℝ) / 4)) := by field_simp
      _ ≤ max 1 (hi / t) * (1 + (h : ℝ)) ^ (-(1 : ℝ) / 4) :=
        mul_le_mul (le_max_right _ _) hdbl (by positivity)
          (le_trans zero_le_one (le_max_left _ _))
