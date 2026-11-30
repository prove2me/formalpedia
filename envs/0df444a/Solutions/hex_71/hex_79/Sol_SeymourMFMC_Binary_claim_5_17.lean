-- Prove2me | solution 1 for SeymourMFMC.Binary.claim_5_17
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:38:47.791636+00:00
-- url     : https://prove2.me/submissions/0f5e0cf6-71ca-4950-a5e4-449ea7967897

import Mathlib
import Definitions.hex_ca.hex_63.Def_SMFC_Basic
import Theorems.hex_d5.hex_b5.Thm_SeymourMFMC_Binary_claim_5_11
import Theorems.hex_3f.hex_b7.Thm_SeymourMFMC_Binary_claim_5_15
import Theorems.hex_2d.hex_d9.Thm_SeymourMFMC_Binary_claim_5_16
import Theorems.hex_f8.hex_94.Thm_SeymourMFMC_Binary_zblock_spec
import Theorems.hex_0b.hex_5b.Thm_SeymourMFMC_Binary_Q6_minor_of_configuration

namespace SeymourMFMC.Binary

/-- The weight `1 + e_a − e_b`: replicate `a`, delete `b`. -/
private def c517_w {α : Type*} [DecidableEq α] (a b : α) : α → ℕ :=
  fun t => if t = a then 2 else if t = b then 0 else 1

private lemma c517_w_int {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b) (t : α) :
    (c517_w a b t : ℤ) = 1 + (if t = a then 1 else 0) - (if t = b then 1 else 0) := by
  unfold c517_w
  by_cases h1 : t = a
  · subst h1; simp [hab]
  · by_cases h2 : t = b
    · subst h2; simp [h1]
    · simp [h1, h2]

private lemma c517_sum_w {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b) (B : Finset α) :
    ((∑ t ∈ B, c517_w a b t : ℕ) : ℤ) =
      B.card + (if a ∈ B then 1 else 0) - (if b ∈ B then 1 else 0) := by
  push_cast
  rw [Finset.sum_congr rfl (fun t _ => c517_w_int hab t)]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp [Finset.sum_ite_eq']

private lemma c517_load_sum {α : Type*} [DecidableEq α] (L : Finset (Finset α))
    (q : Finset α → ℕ) :
    ∑ x ∈ ground L, ∑ A ∈ L.filter (fun A => x ∈ A), q A = ∑ A ∈ L, q A * A.card := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A hA => ?_
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
  congr 2
  ext z
  simp only [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨subset_ground hA h, h⟩⟩

private lemma c517_load_sum_B {α : Type*} [DecidableEq α] (L : Finset (Finset α))
    (q : Finset α → ℕ) (B : Finset α) :
    ∑ x ∈ B, ∑ A ∈ L.filter (fun A => x ∈ A), q A = ∑ A ∈ L, q A * (A ∩ B).card := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
  congr 2
  ext z
  simp only [Finset.mem_filter, Finset.mem_inter, and_comm]

/-- `m_w` for `w = 1 + e_a − e_b` with `a, b` in different points. -/
private lemma c517_mW {α : Type*} [DecidableEq α] {L : Finset (Finset α)}
    (hL : IsClutter L) (hbin : IsBinary L) {a b : α} (ha : a ∈ ground L) (hb : b ∈ ground L)
    (hab : b ∉ point L a) :
    (mW L (c517_w a b) : ℤ) =
      msum L + 2 * ((point L a).card - (point L b).card) + 2 := by
  have hne : a ≠ b := fun h => hab (h ▸ mem_point_self L a)
  have hba : a ∉ point L b := fun h => hab (mem_point_comm hL hbin hb h)
  -- inner sums
  have hc : ∀ u ∈ ground L, ((∑ v ∈ point L u, c517_w a b v : ℕ) : ℤ) =
      (point L u).card + (if a ∈ point L u then 1 else 0) - (if b ∈ point L u then 1 else 0) :=
    fun u _ => c517_sum_w hne _
  have hpa : (ground L).filter (fun u => a ∈ point L u) = point L a := by
    ext u
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hu, h⟩; exact mem_point_comm hL hbin hu h
    · intro h; exact ⟨point_subset_ground ha h, mem_point_comm hL hbin ha h⟩
  have hpb : (ground L).filter (fun u => b ∈ point L u) = point L b := by
    ext u
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hu, h⟩; exact mem_point_comm hL hbin hu h
    · intro h; exact ⟨point_subset_ground hb h, mem_point_comm hL hbin hb h⟩
  unfold mW msum
  push_cast
  have step : ∀ u ∈ ground L, (c517_w a b u : ℤ) * ((∑ v ∈ point L u, c517_w a b v : ℕ) : ℤ) =
      ((point L u).card + (if a ∈ point L u then 1 else 0) - (if b ∈ point L u then 1 else 0))
      + (if u = a then ((point L a).card + 1 : ℤ) else 0)
      - (if u = b then ((point L b).card - 1 : ℤ) else 0) := by
    intro u hu
    rw [hc u hu, c517_w_int hne u]
    by_cases h1 : u = a
    · subst h1
      simp [mem_point_self, hab, hne]
      ring
    · by_cases h2 : u = b
      · subst h2
        simp [mem_point_self, hba, h1]
      · simp [h1, h2]
  have := Finset.sum_congr rfl step
  push_cast at this
  rw [this]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos ha, if_pos hb]
  rw [Finset.sum_boole, Finset.sum_boole, hpa, hpb]
  ring


private lemma c517_wB_ge {α : Type*} [DecidableEq α] {L : Finset (Finset α)} {a b : α}
    (hne : a ≠ b) (hba : ∀ B ∈ mb L, b ∈ B → a ∈ B) :
    ∀ B ∈ blocker L, tau L ≤ ∑ t ∈ B, c517_w a b t := by
  intro B hB
  have h := c517_sum_w hne B
  have hc := tau_le_card hB
  by_cases hct : B.card = tau L
  · have hBm : B ∈ mb L := mem_mb.2 ⟨hB, hct⟩
    by_cases hbB : b ∈ B
    · have haB := hba B hBm hbB
      simp only [haB, hbB, if_true] at h
      omega
    · simp only [hbB, if_false] at h
      split_ifs at h <;> omega
  · split_ifs at h <;> omega

/-- The packing of `L_w`, `w = 1 + e_a − e_b`, for `a → b`, `b → a`, `|⟨a⟩| ≥ |⟨b⟩|`
(Seymour (5.13)/(5.17)), via (5.8). -/
private lemma c517_pack_pair {α : Type*} [DecidableEq α] {L : Finset (Finset α)}
    (hL : MinCE L) {a b : α} (hab_arr : Arrow L a b) (hba_arr : Arrow L b a)
    (hcard : (point L b).card ≤ (point L a).card) :
    tauW L (c517_w a b) = tau L ∧ CritW L (c517_w a b) ∧
      ∃ q : Finset α → ℕ,
        (∀ x ∈ ground L, ∑ A ∈ L.filter (fun A => x ∈ A), q A = c517_w a b x) ∧
          ∑ A ∈ L, q A = tau L := by
  have ha : a ∈ ground L := hab_arr.1
  have hb : b ∈ ground L := hab_arr.2.1
  have hab : b ∉ point L a := hab_arr.2.2.2
  have hne : a ≠ b := fun h => hab (h ▸ mem_point_self L a)
  have hmb : ∀ B ∈ mb L, (a ∈ B ↔ b ∈ B) :=
    fun B hB => ⟨hab_arr.2.2.1 B hB, hba_arr.2.2.1 B hB⟩
  have hwmb : ∀ B ∈ mb L, ∑ t ∈ B, c517_w a b t = tau L := by
    intro B hB
    have h := c517_sum_w hne B
    have hc := (mem_mb.1 hB).2
    by_cases haB : a ∈ B
    · have hbB := (hmb B hB).1 haB
      simp only [haB, hbB, if_true] at h
      omega
    · have hbB : b ∉ B := fun h' => haB ((hmb B hB).2 h')
      simp only [haB, hbB, if_false] at h
      omega
  have hwge := c517_wB_ge (L := L) hne (fun B hB h => (hmb B hB).2 h)
  have hBne : (blocker L).Nonempty := blocker_nonempty hL.clutter hL.ne_single
  obtain ⟨B0, hB0, -⟩ := exists_mb_of_critical hL.critical ha
  have htau : tauW L (c517_w a b) = tau L := by
    apply le_antisymm
    · have := tauW_le (c517_w a b) (mem_mb.1 hB0).1
      rw [hwmb B0 hB0] at this
      exact this
    · obtain ⟨B, hB, hBeq⟩ := exists_tauW (c517_w a b) hBne
      rw [← hBeq]
      exact hwge B hB
  have hcrit : CritW L (c517_w a b) := by
    intro u hu _
    obtain ⟨B, hB, huB⟩ := exists_mb_of_critical hL.critical hu
    exact ⟨B, (mem_mb.1 hB).1, huB, by rw [hwmb B hB, htau]⟩
  have hsum : ∑ u ∈ ground L, c517_w a b u = (ground L).card := by
    have h := c517_sum_w hne (ground L)
    simp only [ha, hb, if_true] at h
    omega
  have hmW : msum L < mW L (c517_w a b) := by
    have h := c517_mW hL.clutter hL.binary ha hb hab
    have : (msum L : ℤ) < mW L (c517_w a b) := by
      rw [h]
      have : ((point L b).card : ℤ) ≤ (point L a).card := by exact_mod_cast hcard
      linarith
    exact_mod_cast this
  have hp := hL.m_max (c517_w a b) htau hcrit hsum hmW
  obtain ⟨q, hq, hv⟩ := (packsW_iff hBne).1 hp
  exact ⟨htau, hcrit, q, load_eq_of_packsW_critW hq hv hcrit, hv.trans htau⟩

private lemma c517_odd_card {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b)
    (B : Finset α) :
    ((B.filter (fun u => Odd (c517_w a b u))).card : ℤ) =
      B.card - (if a ∈ B then 1 else 0) - (if b ∈ B then 1 else 0) := by
  rw [Finset.card_filter]
  push_cast
  have h : ∀ u, (if Odd (c517_w a b u) then (1 : ℤ) else 0) =
      1 - (if u = a then 1 else 0) - (if u = b then 1 else 0) := by
    intro u
    unfold c517_w
    by_cases h1 : u = a
    · subst h1; simp [hab]
    · by_cases h2 : u = b
      · subst h2; simp [h1]
      · simp [h1, h2]
  rw [Finset.sum_congr rfl (fun u _ => h u)]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  simp [Finset.sum_ite_eq']

/-- Packings of value `τ` with loads `w`, `∑ w = |E|`, and `|E| ≤ 3τ` use only triples. -/
private lemma c517_card3 {α : Type*} [DecidableEq α] {L : Finset (Finset α)} (hL : MinCE L)
    (w : α → ℕ) (q : Finset α → ℕ)
    (hload : ∀ x ∈ ground L, ∑ A ∈ L.filter (fun A => x ∈ A), q A = w x)
    (hsumw : ∑ x ∈ ground L, w x = (ground L).card) (hv : ∑ A ∈ L, q A = tau L)
    (hg : (ground L).card ≤ 3 * tau L) :
    ∀ A ∈ L, 0 < q A → A.card = 3 := by
  have h1 : ∑ A ∈ L, q A * A.card = (ground L).card := by
    rw [← c517_load_sum, ← hsumw]
    exact Finset.sum_congr rfl hload
  have hle : ∀ A ∈ L, q A * 3 ≤ q A * A.card :=
    fun A hA => Nat.mul_le_mul_left _ (claim_5_16 L hL A hA)
  have h2 : ∑ A ∈ L, q A * 3 = 3 * tau L := by
    rw [← Finset.sum_mul, hv, mul_comm]
  have heq : ∑ A ∈ L, q A * 3 = ∑ A ∈ L, q A * A.card := by
    apply le_antisymm (Finset.sum_le_sum hle)
    omega
  have := (Finset.sum_eq_sum_iff_of_le hle).1 heq
  intro A hA hq
  have := this A hA
  exact (Nat.eq_of_mul_eq_mul_left hq this).symm

/-- A class `K` of `Z` contains a pair `a → b`, `b → a` with `|⟨a⟩| ≥ |⟨b⟩|`. -/
private lemma c517_block_pair {α : Type*} [DecidableEq α] {L : Finset (Finset α)}
    (hL : MinCE L) {K : Finset α} (hK : K ∈ Zblocks L) :
    ∃ a ∈ K, ∃ b ∈ K, Arrow L a b ∧ Arrow L b a ∧ (point L b).card ≤ (point L a).card := by
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hK
  obtain ⟨⟨y, hyZ, hyz, hzy, hK', -, -⟩, -⟩ := zblock_spec L hL z hz
  have hzK : z ∈ Zblock L z := by rw [hK']; exact Finset.mem_union_left _ (mem_point_self L z)
  have hyK : y ∈ Zblock L z := by rw [hK']; exact Finset.mem_union_right _ (mem_point_self L y)
  by_cases hc : (point L y).card ≤ (point L z).card
  · exact ⟨z, hzK, y, hyK, hzy, hyz, hc⟩
  · exact ⟨y, hyK, z, hzK, hyz, hzy, by omega⟩

/-- Every class meets ... : for `K ∈ Zblocks`, `B ∈ mb(L)` meeting `K` includes `K`. -/
private lemma c517_mb_sub {α : Type*} [DecidableEq α] {L : Finset (Finset α)}
    (hL : MinCE L) {K : Finset α} (hK : K ∈ Zblocks L) {B : Finset α} (hB : B ∈ mb L)
    (hBK : (B ∩ K).Nonempty) : K ⊆ B := by
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hK
  exact (zblock_spec L hL z hz).2.2.2.2 B hB hBK

private lemma c517_self_mem {α : Type*} [DecidableEq α] (L : Finset (Finset α)) (z : α) :
    z ∈ Zblock L z := Finset.mem_union_left _ (mem_point_self L z)

private lemma c517_block_sub {α : Type*} [DecidableEq α] {L : Finset (Finset α)}
    (hL : MinCE L) {K : Finset α} (hK : K ∈ Zblocks L) : K ⊆ Zset L := by
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hK
  exact (zblock_spec L hL z hz).2.1

/-- The weight of `(L'\A₃)`: `1 + e_x − e_b − 1_{A₃}`. -/
private def c517_w3 {α : Type*} [DecidableEq α] (x b : α) (A3 : Finset α) : α → ℕ :=
  fun t => c517_w x b t - (if t ∈ A3 then 1 else 0)

/-- Case `Z ≠ E(L)` of (5.17): contradiction. -/
private lemma c517_caseA {α : Type*} [DecidableEq α] {L : Finset (Finset α)} (hL : MinCE L)
    (Bf : Finset α → Finset α) (hBfmb : ∀ K ∈ Zblocks L, Bf K ∈ mb L)
    (hKB : ∀ K ∈ Zblocks L, K ⊆ Bf K)
    (hcov : ∀ u ∈ ground L, ∃ K ∈ Zblocks L, u ∈ Bf K)
    (huniq : ∀ u ∈ ground L, ∀ K ∈ Zblocks L, ∀ K' ∈ Zblocks L, u ∈ Bf K → u ∈ Bf K' → K = K')
    (hg : (ground L).card ≤ 3 * tau L) (htwo : ∀ K ∈ Zblocks L, ∃ K' ∈ Zblocks L, K' ≠ K)
    (x : α) (hx : x ∈ ground L) (hxZ : x ∉ Zset L) : False := by
  obtain ⟨z, hz, hzx⟩ := claim_5_11 L hL x hx hxZ
  have hK1 : Zblock L z ∈ Zblocks L := Finset.mem_image_of_mem _ hz
  obtain ⟨a, haK, b, hbK, hab, hba, hcard⟩ := c517_block_pair hL hK1
  obtain ⟨htau1, hcrit1, q1, hload1, hv1⟩ := c517_pack_pair hL hab hba hcard
  have ha : a ∈ ground L := hab.1
  have hb : b ∈ ground L := hab.2.1
  have hne_ab : a ≠ b := fun h => hab.2.2.2 (h ▸ mem_point_self L a)
  have haZ : a ∈ Zset L := c517_block_sub hL hK1 haK
  have hbZ : b ∈ Zset L := c517_block_sub hL hK1 hbK
  have hxa : x ≠ a := fun h => hxZ (h ▸ haZ)
  have hxb : x ≠ b := fun h => hxZ (h ▸ hbZ)
  have hB1mb := hBfmb _ hK1
  have hxB1 : x ∈ Bf (Zblock L z) := hzx.2.2.1 _ hB1mb (hKB _ hK1 (c517_self_mem L z))
  have hbB1 : b ∈ Bf (Zblock L z) := hKB _ hK1 hbK
  have hbx : ∀ B ∈ mb L, b ∈ B → x ∈ B := by
    intro B hB hbB
    have hsub := c517_mb_sub hL hK1 hB ⟨b, Finset.mem_inter.2 ⟨hbB, hbK⟩⟩
    exact hzx.2.2.1 B hB (hsub (c517_self_mem L z))
  have hsum1 : ∑ u ∈ ground L, c517_w a b u = (ground L).card := by
    have h := c517_sum_w hne_ab (ground L)
    simp only [ha, hb, if_true] at h
    omega
  have hcard3 := c517_card3 hL _ q1 hload1 hsum1 hv1 hg
  have hlx : ∑ A ∈ L.filter (fun A => x ∈ A), q1 A ≠ 0 := by
    rw [hload1 x hx]; unfold c517_w; simp [hxa, hxb]
  obtain ⟨A3, hA3f, hqA3⟩ := Finset.exists_ne_zero_of_sum_ne_zero hlx
  obtain ⟨hA3, hxA3⟩ := Finset.mem_filter.1 hA3f
  have hA3c : A3.card = 3 := hcard3 A3 hA3 (Nat.pos_of_ne_zero hqA3)
  have hbA3 : b ∉ A3 := by
    intro hbA
    have h0 := hload1 b hb
    have hw : c517_w a b b = 0 := by unfold c517_w; simp [hne_ab.symm]
    rw [hw, Finset.sum_eq_zero_iff] at h0
    exact hqA3 (h0 A3 (Finset.mem_filter.2 ⟨hA3, hbA⟩))
  have hw2pos : ∀ t ∈ A3, 1 ≤ c517_w x b t := by
    intro t ht
    have : t ≠ b := fun h => hbA3 (h ▸ ht)
    unfold c517_w
    split_ifs <;> omega
  have hw3add : ∀ B : Finset α,
      ∑ t ∈ B, c517_w3 x b A3 t + (A3 ∩ B).card = ∑ t ∈ B, c517_w x b t := by
    intro B
    have : (A3 ∩ B).card = ∑ t ∈ B, (if t ∈ A3 then 1 else 0) := by
      rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter]
    rw [this, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    unfold c517_w3
    split_ifs with h
    · have := hw2pos t h; omega
    · omega
  have hwge2 := c517_wB_ge (L := L) hxb hbx
  have hBw2 : ∀ K ∈ Zblocks L, ∑ t ∈ Bf K, c517_w x b t = tau L := by
    intro K hK
    have hc := (mem_mb.1 (hBfmb K hK)).2
    have h := c517_sum_w hxb (Bf K)
    by_cases hKK : K = Zblock L z
    · subst hKK
      simp only [hxB1, hbB1, if_true] at h
      omega
    · have hxK : x ∉ Bf K := fun h => hKK (huniq x hx K hK _ hK1 h hxB1)
      have hbK' : b ∉ Bf K := fun h => hKK (huniq b hb K hK _ hK1 h hbB1)
      simp only [hxK, hbK', if_false] at h
      omega
  have hBne : (blocker L).Nonempty := blocker_nonempty hL.clutter hL.ne_single
  have htau2 : tauW L (c517_w x b) = tau L := by
    apply le_antisymm
    · have := tauW_le (c517_w x b) (mem_mb.1 hB1mb).1
      rw [hBw2 _ hK1] at this
      exact this
    · obtain ⟨B, hB, hBe⟩ := exists_tauW (c517_w x b) hBne
      rw [← hBe]
      exact hwge2 B hB
  have hcrit2 : CritW L (c517_w x b) := by
    intro u hu _
    obtain ⟨K, hK, huK⟩ := hcov u hu
    exact ⟨Bf K, (mem_mb.1 (hBfmb K hK)).1, huK, by rw [htau2, hBw2 K hK]⟩
  obtain ⟨K2, hK2, hK21⟩ := htwo _ hK1
  have hB2 := (mem_mb.1 (hBfmb K2 hK2)).1
  have htau3lt : tauW L (c517_w3 x b A3) < tau L := by
    have h1 := tauW_le (c517_w3 x b A3) hB2
    have h2 := hw3add (Bf K2)
    have h3 := (blocker_meets hB2 hA3).card_pos
    rw [hBw2 K2 hK2] at h2
    omega
  have htau3ge : tau L ≤ tauW L (c517_w3 x b A3) + 1 := by
    obtain ⟨B, hB, hBe⟩ := exists_tauW (c517_w3 x b A3) hBne
    rw [← hBe]
    have hadd := hw3add B
    have hge2 := hwge2 B hB
    have hodd := hL.binary A3 hA3 B hB
    have hle3 : (A3 ∩ B).card ≤ 3 := hA3c ▸ Finset.card_le_card Finset.inter_subset_left
    have hcases : (A3 ∩ B).card = 1 ∨ (A3 ∩ B).card = 3 := by
      rcases hodd with ⟨k, hk⟩
      omega
    rcases hcases with h1 | h3
    · omega
    · have hsub : A3 ⊆ B := by
        have : A3 ∩ B = A3 :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
        rw [← this]
        exact Finset.inter_subset_right
      have hxB : x ∈ B := hsub hxA3
      have hBg := blocker_subset_ground hB
      have hl : ∑ t ∈ B, ∑ A ∈ L.filter (fun A => t ∈ A), q1 A = ∑ t ∈ B, c517_w a b t :=
        Finset.sum_congr rfl (fun t ht => hload1 t (hBg ht))
      rw [c517_load_sum_B] at hl
      have hlow : tau L + 2 ≤ ∑ A ∈ L, q1 A * (A ∩ B).card := by
        rw [← Finset.add_sum_erase L _ hA3, ← hv1, ← Finset.add_sum_erase L _ hA3]
        have : ∑ A ∈ L.erase A3, q1 A ≤ ∑ A ∈ L.erase A3, q1 A * (A ∩ B).card :=
          Finset.sum_le_sum (fun A hA => Nat.le_mul_of_pos_right _
            (blocker_meets hB (Finset.mem_of_mem_erase hA)).card_pos)
        rw [h3]
        have := Nat.pos_of_ne_zero hqA3
        omega
      have hs1 := c517_sum_w hne_ab B
      have hs2 := c517_sum_w hxb B
      simp only [hxB, if_true] at hs2
      split_ifs at hs1 hs2 <;> omega
  have hp3 := hL.tau_min _ htau3lt
  obtain ⟨q3, hq3, hv3⟩ := (packsW_iff hBne).1 hp3
  have hq2 : ∀ t ∈ ground L,
      ∑ A ∈ L.filter (fun A => t ∈ A), (q3 A + (if A = A3 then 1 else 0)) ≤ c517_w x b t := by
    intro t ht
    have h3 := hq3 t ht
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
    unfold c517_w3 at h3
    by_cases htA : t ∈ A3
    · have := hw2pos t htA
      simp only [htA, if_true, Finset.mem_filter, hA3, true_and] at h3 ⊢
      omega
    · simp only [htA, if_false, Finset.mem_filter, and_false] at h3 ⊢
      omega
  have hv2 : ∑ A ∈ L, (q3 A + (if A = A3 then 1 else 0)) = tau L := by
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos hA3, hv3]
    omega
  have hp2 : PacksW L (c517_w x b) := packsW_of_le hBne _ hq2 (by rw [htau2, hv2])
  have hp1 : PacksW L (c517_w a b) :=
    packsW_of_le hBne q1 (fun t ht => (hload1 t ht).le) (by rw [htau1, hv1])
  have P1 := parity_of_packsW hL.binary hp1 hcrit1
  have P2 := parity_of_packsW hL.binary hp2 hcrit2
  have hxpt : x ∈ point L a := by
    rw [mem_point_iff hL.clutter hL.binary ha]
    refine ⟨hx, fun B hB => ?_⟩
    have e1 := P1 B hB
    have e2 := P2 B hB
    rw [htau1] at e1
    rw [htau2] at e2
    have o1 := c517_odd_card hne_ab B
    have o2 := c517_odd_card hxb B
    constructor
    · intro haB
      by_contra hxB
      simp only [haB, hxB, if_true, if_false] at o1 o2
      split_ifs at o1 o2 <;> omega
    · intro hxB
      by_contra haB
      simp only [haB, hxB, if_true, if_false] at o1 o2
      split_ifs at o1 o2 <;> omega
  exact hxZ ((zblock_spec L hL a haZ).2.1 (Finset.mem_union_left _ hxpt))

private lemma c517_partner {α : Type*} [DecidableEq α] {L : Finset (Finset α)} (hL : MinCE L)
    {K : Finset α} (hK : K ∈ Zblocks L) {u : α} (hu : u ∈ K) :
    ∃ v ∈ K, v ∉ point L u := by
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hK
  obtain ⟨⟨y, hyZ, -, -, hK', hdisj, -⟩, -⟩ := zblock_spec L hL z hz
  have hzg : z ∈ ground L := (Finset.mem_filter.1 hz).1
  have hyg : y ∈ ground L := (Finset.mem_filter.1 hyZ).1
  rw [hK'] at hu ⊢
  rcases Finset.mem_union.1 hu with h | h
  · refine ⟨y, Finset.mem_union_right _ (mem_point_self L y), ?_⟩
    rw [point_eq_of_mem hL.clutter hL.binary hzg h]
    exact fun h' => Finset.disjoint_left.1 hdisj h' (mem_point_self L y)
  · refine ⟨z, Finset.mem_union_left _ (mem_point_self L z), ?_⟩
    rw [point_eq_of_mem hL.clutter hL.binary hyg h]
    exact fun h' => Finset.disjoint_left.1 hdisj (mem_point_self L z) h'

private lemma c517_pair_iff {α : Type*} [DecidableEq α] {C K : Finset α} {a b : α}
    {others : Finset α} (hC : C ⊆ insert a (insert b others)) (hoK : Disjoint others K)
    (haK : a ∈ K) (hbK : b ∈ K) (hab : a ≠ b) (hev : Even (C ∩ K).card) :
    (a ∈ C ↔ b ∈ C) := by
  have hsub : C ∩ K ⊆ {a, b} := by
    intro u hu
    rcases Finset.mem_inter.1 hu with ⟨huC, huK⟩
    have := hC huC
    simp only [Finset.mem_insert] at this
    rcases this with rfl | rfl | h
    · simp
    · simp
    · exact absurd huK (Finset.disjoint_left.1 hoK h)
  constructor
  · intro haC
    by_contra hbC
    have : C ∩ K = {a} := by
      apply Finset.Subset.antisymm
      · intro u hu
        have := hsub hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl
        · simp
        · exact absurd (Finset.mem_inter.1 hu).1 hbC
      · intro u hu
        rw [Finset.mem_singleton] at hu
        subst hu
        exact Finset.mem_inter.2 ⟨haC, haK⟩
    rw [this, Finset.card_singleton] at hev
    exact Nat.not_even_one hev
  · intro hbC
    by_contra haC
    have : C ∩ K = {b} := by
      apply Finset.Subset.antisymm
      · intro u hu
        have := hsub hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl
        · exact absurd (Finset.mem_inter.1 hu).1 haC
        · simp
      · intro u hu
        rw [Finset.mem_singleton] at hu
        subst hu
        exact Finset.mem_inter.2 ⟨hbC, hbK⟩
    rw [this, Finset.card_singleton] at hev
    exact Nat.not_even_one hev

private lemma c517_Z6 {α : Type*} [DecidableEq α] (a1 a2 a3 b1 b2 b3 : α) :
    (Finset.univ.image ![a1, a2, a3] ∪ Finset.univ.image ![b1, b2, b3]) =
      ({a1, b1, a2, b2, a3, b3} : Finset α) := by
  ext u
  simp [Fin.exists_fin_succ]
  tauto

private lemma c517_sub2 {α : Type*} [DecidableEq α] (a1 a2 a3 b1 b2 b3 : α) :
    ({a1, b1, a2, b2, a3, b3} : Finset α) ⊆ {a2, b2, a1, b1, a3, b3} := by
  intro u hu
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
  tauto

private lemma c517_sub3 {α : Type*} [DecidableEq α] (a1 a2 a3 b1 b2 b3 : α) :
    ({a1, b1, a2, b2, a3, b3} : Finset α) ⊆ {a3, b3, a1, b1, a2, b2} := by
  intro u hu
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
  tauto

private lemma c517_subA {α : Type*} [DecidableEq α] (a1 a2 a3 b1 b2 b3 : α) :
    ({a1, a2, a3} : Finset α) ⊆ {a1, b1, a2, b2, a3, b3} := by
  intro u hu
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
  tauto

/-- The case `Z = E(L)`: `L` is a replication of `Q₆`, which yields a `Q₆` minor by (5.1). -/
private lemma c517_q6 {α : Type*} [DecidableEq α] {L : Finset (Finset α)} (hL : MinCE L)
    {K1 K2 K3 : Finset α} (hK1 : K1 ∈ Zblocks L) (hK2 : K2 ∈ Zblocks L) (hK3 : K3 ∈ Zblocks L)
    (h12 : K1 ≠ K2) (h13 : K1 ≠ K3) (h23 : K2 ≠ K3)
    (hB1 : K1 ∈ blocker L) (hB2 : K2 ∈ blocker L) (hB3 : K3 ∈ blocker L)
    (d12 : Disjoint K1 K2) (d13 : Disjoint K1 K3) (d23 : Disjoint K2 K3)
    {a1 a2 a3 b1 b2 b3 : α} (ha1 : a1 ∈ K1) (hb1 : b1 ∈ K1) (hp1 : b1 ∉ point L a1)
    (ha2 : a2 ∈ K2) (hb2 : b2 ∈ K2) (hp2 : b2 ∉ point L a2)
    (ha3 : a3 ∈ K3) (hb3 : b3 ∈ K3) (hp3 : b3 ∉ point L a3)
    {A : Finset α} (hA : A ∈ L) (hAeq : A = {a1, a2, a3}) : HasQ6Minor L := by
  have dne : ∀ {u v : α} {K K' : Finset α}, Disjoint K K' → u ∈ K → v ∈ K' → u ≠ v := by
    rintro u v K K' hd hu hv rfl
    exact Finset.disjoint_left.1 hd hu hv
  have pne : ∀ {u v : α}, v ∉ point L u → u ≠ v := by
    rintro u v h rfl
    exact h (mem_point_self L u)
  have n1 : a1 ≠ b1 := pne hp1
  have n2 : a2 ≠ b2 := pne hp2
  have n3 : a3 ≠ b3 := pne hp3
  have n4 : a1 ≠ a2 := dne d12 ha1 ha2
  have n5 : a1 ≠ b2 := dne d12 ha1 hb2
  have n6 : a1 ≠ a3 := dne d13 ha1 ha3
  have n7 : a1 ≠ b3 := dne d13 ha1 hb3
  have n8 : b1 ≠ a2 := dne d12 hb1 ha2
  have n9 : b1 ≠ b2 := dne d12 hb1 hb2
  have n10 : b1 ≠ a3 := dne d13 hb1 ha3
  have n11 : b1 ≠ b3 := dne d13 hb1 hb3
  have n12 : a2 ≠ a3 := dne d23 ha2 ha3
  have n13 : a2 ≠ b3 := dne d23 ha2 hb3
  have n14 : b2 ≠ a3 := dne d23 hb2 ha3
  have n15 : b2 ≠ b3 := dne d23 hb2 hb3
  have hZ6 := c517_Z6 a1 a2 a3 b1 b2 b3
  have c12 := claim_5_15 L hL K1 K2 hK1 hK2 h12 a1 b1 a2 b2 ha1 hb1 hp1 ha2 hb2 hp2
  have c13 := claim_5_15 L hL K1 K3 hK1 hK3 h13 a1 b1 a3 b3 ha1 hb1 hp1 ha3 hb3 hp3
  have c23 := claim_5_15 L hL K2 K3 hK2 hK3 h23 a2 b2 a3 b3 ha2 hb2 hp2 ha3 hb3 hp3
  have g1 := blocker_subset_ground hB1
  have g2 := blocker_subset_ground hB2
  have g3 := blocker_subset_ground hB3
  refine Q6_minor_of_configuration L hL.clutter hL.binary ![a1, a2, a3] ![b1, b2, b3] A hA
    ?_ ?_ ?_ ?_ ?_ ?_ <;> try rw [hZ6]
  · rw [Finset.card_insert_of_notMem (by simp [n1, n4, n5, n6, n7]),
      Finset.card_insert_of_notMem (by simp [n8, n9, n10, n11]),
      Finset.card_insert_of_notMem (by simp [n2, n12, n13]),
      Finset.card_insert_of_notMem (by simp [n14, n15]),
      Finset.card_insert_of_notMem (by simp [n3])]
    simp
  · intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [g1 ha1, g1 hb1, g2 ha2, g2 hb2, g3 ha3, g3 hb3]
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | exact c12 | exact c13 | exact c23
  · intro C hCsub hC
    have hev : ∀ K ∈ blocker L, Even (C ∩ K).card := hC.2.1.2
    have e1 : a1 ∈ C ↔ b1 ∈ C := by
      refine c517_pair_iff (others := {a2, b2, a3, b3}) hCsub ?_ ha1 hb1 n1 (hev K1 hB1)
      rw [Finset.disjoint_left]
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl
      exacts [Finset.disjoint_right.1 d12 ha2, Finset.disjoint_right.1 d12 hb2,
        Finset.disjoint_right.1 d13 ha3, Finset.disjoint_right.1 d13 hb3]
    have e2 : a2 ∈ C ↔ b2 ∈ C := by
      refine c517_pair_iff (others := {a1, b1, a3, b3}) ?_ ?_ ha2 hb2 n2 (hev K2 hB2)
      · exact (hCsub.trans (c517_sub2 a1 a2 a3 b1 b2 b3))
      · rw [Finset.disjoint_left]
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl
        exacts [Finset.disjoint_left.1 d12 ha1, Finset.disjoint_left.1 d12 hb1,
          Finset.disjoint_right.1 d23 ha3, Finset.disjoint_right.1 d23 hb3]
    have e3 : a3 ∈ C ↔ b3 ∈ C := by
      refine c517_pair_iff (others := {a1, b1, a2, b2}) ?_ ?_ ha3 hb3 n3 (hev K3 hB3)
      · exact (hCsub.trans (c517_sub3 a1 a2 a3 b1 b2 b3))
      · rw [Finset.disjoint_left]
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl
        exacts [Finset.disjoint_left.1 d13 ha1, Finset.disjoint_left.1 d13 hb1,
          Finset.disjoint_left.1 d23 ha2, Finset.disjoint_left.1 d23 hb2]
    have hmem : ∀ u ∈ C, u = a1 ∨ u = b1 ∨ u = a2 ∨ u = b2 ∨ u = a3 ∨ u = b3 := by
      intro u hu
      have := hCsub hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      exact this
    -- a two-element circuit is a parallel pair
    have hpair : ∀ {u v : α}, v ∈ ground L → IsCircuit L {u, v} → v ∈ point L u := by
      intro u v hv hc
      unfold point
      exact Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hv, hc⟩)
    by_cases p1 : a1 ∈ C <;> by_cases p2 : a2 ∈ C <;> by_cases p3 : a3 ∈ C
    · exfalso
      refine hC.2.2 {a1, b1, a2, b2} (Finset.mem_ssubsets.2 ?_) (by simp) c12.2.1
      refine Finset.ssubset_iff_subset_ne.2 ⟨?_, ?_⟩
      · intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl
        exacts [p1, e1.1 p1, p2, e2.1 p2]
      · intro h
        have : a3 ∈ ({a1, b1, a2, b2} : Finset α) := h ▸ p3
        simp [n6.symm, n10.symm, n12.symm, n14.symm] at this
    · refine ⟨0, 1, by decide, ?_⟩
      show C = {a1, b1, a2, b2}
      ext u
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hu
        rcases hmem u hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact absurd hu p3 | exact absurd hu (fun h => p3 (e3.2 h)) | simp
      · rintro (rfl | rfl | rfl | rfl)
        exacts [p1, e1.1 p1, p2, e2.1 p2]
    · refine ⟨0, 2, by decide, ?_⟩
      show C = {a1, b1, a3, b3}
      ext u
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hu
        rcases hmem u hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact absurd hu p2 | exact absurd hu (fun h => p2 (e2.2 h)) | simp
      · rintro (rfl | rfl | rfl | rfl)
        exacts [p1, e1.1 p1, p3, e3.1 p3]
    · exfalso
      have hCeq : C = {a1, b1} := by
        ext u
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hu
          rcases hmem u hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
            first | exact absurd hu p2 | exact absurd hu (fun h => p2 (e2.2 h)) | exact absurd hu p3 | exact absurd hu (fun h => p3 (e3.2 h)) | simp
        · rintro (rfl | rfl)
          exacts [p1, e1.1 p1]
      rw [hCeq] at hC
      exact hp1 (hpair (g1 hb1) hC)
    · refine ⟨1, 2, by decide, ?_⟩
      show C = {a2, b2, a3, b3}
      ext u
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hu
        rcases hmem u hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact absurd hu p1 | exact absurd hu (fun h => p1 (e1.2 h)) | simp
      · rintro (rfl | rfl | rfl | rfl)
        exacts [p2, e2.1 p2, p3, e3.1 p3]
    · exfalso
      have hCeq : C = {a2, b2} := by
        ext u
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hu
          rcases hmem u hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
            first | exact absurd hu p1 | exact absurd hu (fun h => p1 (e1.2 h)) | exact absurd hu p3 | exact absurd hu (fun h => p3 (e3.2 h)) | simp
        · rintro (rfl | rfl)
          exacts [p2, e2.1 p2]
      rw [hCeq] at hC
      exact hp2 (hpair (g2 hb2) hC)
    · exfalso
      have hCeq : C = {a3, b3} := by
        ext u
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hu
          rcases hmem u hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
            first | exact absurd hu p1 | exact absurd hu (fun h => p1 (e1.2 h)) | exact absurd hu p2 | exact absurd hu (fun h => p2 (e2.2 h)) | simp
        · rintro (rfl | rfl)
          exacts [p3, e3.1 p3]
      rw [hCeq] at hC
      exact hp3 (hpair (g3 hb3) hC)
    · exfalso
      obtain ⟨u, hu⟩ := hC.1
      rcases hmem u hu with rfl | rfl | rfl | rfl | rfl | rfl
      · exact p1 hu
      · exact p1 (e1.2 hu)
      · exact p2 hu
      · exact p2 (e2.2 hu)
      · exact p3 hu
      · exact p3 (e3.2 hu)
  · intro i
    left
    rw [hAeq]
    fin_cases i
    · exact ⟨by simp, by simp [n1.symm, n8, n10]⟩
    · exact ⟨by simp, by simp [n5.symm, n9.symm, n2.symm, n14]⟩
    · exact ⟨by simp, by simp [n7.symm, n11.symm, n13.symm, n3.symm]⟩
  · intro A' hA' hsub
    have hAS : A ⊆ ({a1, b1, a2, b2, a3, b3} : Finset α) := hAeq ▸ c517_subA a1 a2 a3 b1 b2 b3
    rw [Finset.sdiff_eq_empty_iff_subset.2 hAS, Finset.sdiff_eq_empty_iff_subset.2]
    exact hsub.trans (Finset.union_subset hAS le_rfl)

private lemma c517_caseB {α : Type*} [DecidableEq α] {L : Finset (Finset α)} (hL : MinCE L)
    (Bf : Finset α → Finset α) (hBfmb : ∀ K ∈ Zblocks L, Bf K ∈ mb L)
    (hKB : ∀ K ∈ Zblocks L, K ⊆ Bf K)
    (hcov : ∀ u ∈ ground L, ∃ K ∈ Zblocks L, u ∈ Bf K)
    (huniq : ∀ u ∈ ground L, ∀ K ∈ Zblocks L, ∀ K' ∈ Zblocks L, u ∈ Bf K → u ∈ Bf K' → K = K')
    (hp3 : (Zblocks L).card = 3) (hg : (ground L).card ≤ 3 * tau L)
    (hZE : ∀ x ∈ ground L, x ∈ Zset L) : False := by
  have hBfK : ∀ K ∈ Zblocks L, Bf K = K := by
    intro K hK
    apply Finset.Subset.antisymm _ (hKB K hK)
    intro u hu
    have hug := blocker_subset_ground (mem_mb.1 (hBfmb K hK)).1 hu
    have hK' : Zblock L u ∈ Zblocks L := Finset.mem_image_of_mem _ (hZE u hug)
    have := huniq u hug K hK (Zblock L u) hK' hu (hKB _ hK' (c517_self_mem L u))
    rw [this]
    exact c517_self_mem L u
  obtain ⟨K1, K2, K3, h12, h13, h23, hZb⟩ := Finset.card_eq_three.1 hp3
  have hK1 : K1 ∈ Zblocks L := by rw [hZb]; simp
  have hK2 : K2 ∈ Zblocks L := by rw [hZb]; simp
  have hK3 : K3 ∈ Zblocks L := by rw [hZb]; simp
  have hB : ∀ K ∈ Zblocks L, K ∈ blocker L :=
    fun K hK => hBfK K hK ▸ (mem_mb.1 (hBfmb K hK)).1
  have hdisj : ∀ K ∈ Zblocks L, ∀ K' ∈ Zblocks L, K ≠ K' → Disjoint K K' := by
    intro K hK K' hK' hne
    rw [Finset.disjoint_left]
    intro u hu hu'
    have hug := blocker_subset_ground (hB K hK) hu
    exact hne (huniq u hug K hK K' hK' (by rw [hBfK K hK]; exact hu)
      (by rw [hBfK K' hK']; exact hu'))
  have hcov3 : ∀ u ∈ ground L, u ∈ K1 ∨ u ∈ K2 ∨ u ∈ K3 := by
    intro u hu
    obtain ⟨K, hK, huK⟩ := hcov u hu
    rw [hBfK K hK] at huK
    rw [hZb] at hK
    simp only [Finset.mem_insert, Finset.mem_singleton] at hK
    rcases hK with rfl | rfl | rfl
    · exact Or.inl huK
    · exact Or.inr (Or.inl huK)
    · exact Or.inr (Or.inr huK)
  obtain ⟨a, haK, b, hbK, hab, hba, hcard⟩ := c517_block_pair hL hK1
  obtain ⟨-, -, q1, hload1, hv1⟩ := c517_pack_pair hL hab hba hcard
  have ha : a ∈ ground L := hab.1
  have hb : b ∈ ground L := hab.2.1
  have hne_ab : a ≠ b := fun h => hab.2.2.2 (h ▸ mem_point_self L a)
  have hsum1 : ∑ u ∈ ground L, c517_w a b u = (ground L).card := by
    have h := c517_sum_w hne_ab (ground L)
    simp only [ha, hb, if_true] at h
    omega
  have hcard3 := c517_card3 hL _ q1 hload1 hsum1 hv1 hg
  have htaupos : 0 < tau L := by
    rw [← (mem_mb.1 (hBfmb K1 hK1)).2, hBfK K1 hK1]
    exact Finset.card_pos.2 ⟨a, haK⟩
  obtain ⟨A, hAL, hqA⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (by rw [hv1]; omega : ∑ A ∈ L, q1 A ≠ 0)
  have hAc := hcard3 A hAL (Nat.pos_of_ne_zero hqA)
  have o1 := hL.binary A hAL K1 (hB K1 hK1)
  have o2 := hL.binary A hAL K2 (hB K2 hK2)
  have o3 := hL.binary A hAL K3 (hB K3 hK3)
  have hAsplit : A = (A ∩ K1) ∪ ((A ∩ K2) ∪ (A ∩ K3)) := by
    ext u
    simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · intro hu
      rcases hcov3 u (subset_ground hAL hu) with h | h | h
      · exact Or.inl ⟨hu, h⟩
      · exact Or.inr (Or.inl ⟨hu, h⟩)
      · exact Or.inr (Or.inr ⟨hu, h⟩)
    · rintro (h | h | h) <;> exact h.1
  have d12 := hdisj K1 hK1 K2 hK2 h12
  have d13 := hdisj K1 hK1 K3 hK3 h13
  have d23 := hdisj K2 hK2 K3 hK3 h23
  have hsum : (A ∩ K1).card + (A ∩ K2).card + (A ∩ K3).card = 3 := by
    rw [← hAc]
    conv_rhs => rw [hAsplit]
    rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
    · omega
    · exact Finset.disjoint_of_subset_left Finset.inter_subset_right
        (Finset.disjoint_of_subset_right Finset.inter_subset_right d23)
    · rw [Finset.disjoint_union_right]
      exact ⟨Finset.disjoint_of_subset_left Finset.inter_subset_right
          (Finset.disjoint_of_subset_right Finset.inter_subset_right d12),
        Finset.disjoint_of_subset_left Finset.inter_subset_right
          (Finset.disjoint_of_subset_right Finset.inter_subset_right d13)⟩
  have c1 : (A ∩ K1).card = 1 := by
    rcases o1 with ⟨k1, hk1⟩; rcases o2 with ⟨k2, hk2⟩; rcases o3 with ⟨k3, hk3⟩; omega
  have c2 : (A ∩ K2).card = 1 := by
    rcases o1 with ⟨k1, hk1⟩; rcases o2 with ⟨k2, hk2⟩; rcases o3 with ⟨k3, hk3⟩; omega
  have c3 : (A ∩ K3).card = 1 := by
    rcases o1 with ⟨k1, hk1⟩; rcases o2 with ⟨k2, hk2⟩; rcases o3 with ⟨k3, hk3⟩; omega
  obtain ⟨a1, e1⟩ := Finset.card_eq_one.1 c1
  obtain ⟨a2, e2⟩ := Finset.card_eq_one.1 c2
  obtain ⟨a3, e3⟩ := Finset.card_eq_one.1 c3
  have m1 : a1 ∈ A ∩ K1 := by rw [e1]; simp
  have m2 : a2 ∈ A ∩ K2 := by rw [e2]; simp
  have m3 : a3 ∈ A ∩ K3 := by rw [e3]; simp
  have hAeq : A = {a1, a2, a3} := by
    rw [hAsplit, e1, e2, e3]
    rfl
  obtain ⟨b1, hb1, hp1⟩ := c517_partner hL hK1 (Finset.mem_inter.1 m1).2
  obtain ⟨b2, hb2, hp2⟩ := c517_partner hL hK2 (Finset.mem_inter.1 m2).2
  obtain ⟨b3, hb3, hp3'⟩ := c517_partner hL hK3 (Finset.mem_inter.1 m3).2
  exact hL.noQ6 (c517_q6 hL hK1 hK2 hK3 h12 h13 h23 (hB K1 hK1) (hB K2 hK2) (hB K3 hK3)
    d12 d13 d23 (Finset.mem_inter.1 m1).2 hb1 hp1 (Finset.mem_inter.1 m2).2 hb2 hp2
    (Finset.mem_inter.1 m3).2 hb3 hp3' hAL hAeq)

private lemma c517_packs_empty {α : Type*} [DecidableEq α] :
    PacksW (∅ : Finset (Finset α)) (fun _ => 1) := by
  refine ⟨fun _ => 0, ?_, ∅, ?_, ?_, ?_⟩
  · intro x hx
    simp
  · rw [mem_blocker]
    refine ⟨Finset.empty_subset _, fun A hA => by simp at hA, fun B' hB' => ?_⟩
    exact absurd hB' (Finset.not_ssubset_empty B')
  · simp
  · intro B' _
    simp

/-- Seymour 1977, (5.17), p. 212: `p ≥ 4`. -/
theorem solution_inner {α : Type*} [DecidableEq α] (L : Finset (Finset α)) (hL : MinCE L) :
    4 ≤ (Zblocks L).card := by
  by_contra hlt
  push Not at hlt
  have hBK : ∀ K ∈ Zblocks L, ∃ B ∈ mb L, K ⊆ B := by
    intro K hK
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hK
    have hzg : z ∈ ground L := (Finset.mem_filter.1 hz).1
    obtain ⟨B, hB, hzB⟩ := exists_mb_of_critical hL.critical hzg
    exact ⟨B, hB, c517_mb_sub hL hK hB ⟨z, Finset.mem_inter.2 ⟨hzB, c517_self_mem L z⟩⟩⟩
  choose! Bf hBfmb hKB using hBK
  have hcov : ∀ u ∈ ground L, ∃ K ∈ Zblocks L, u ∈ Bf K := by
    intro u hu
    by_cases huZ : u ∈ Zset L
    · have hK : Zblock L u ∈ Zblocks L := Finset.mem_image_of_mem _ huZ
      exact ⟨_, hK, hKB _ hK (c517_self_mem L u)⟩
    · obtain ⟨z, hz, hzu⟩ := claim_5_11 L hL u hu huZ
      have hK : Zblock L z ∈ Zblocks L := Finset.mem_image_of_mem _ hz
      exact ⟨_, hK, hzu.2.2.1 _ (hBfmb _ hK) (hKB _ hK (c517_self_mem L z))⟩
  have hcardB : ∀ K ∈ Zblocks L, (Bf K).card = tau L := fun K hK => (mem_mb.1 (hBfmb K hK)).2
  have hgle : (ground L).card ≤ (Zblocks L).card * tau L := by
    calc (ground L).card ≤ ((Zblocks L).biUnion Bf).card := by
          apply Finset.card_le_card
          intro u hu
          obtain ⟨K, hK, huK⟩ := hcov u hu
          exact Finset.mem_biUnion.2 ⟨K, hK, huK⟩
      _ ≤ ∑ K ∈ Zblocks L, (Bf K).card := Finset.card_biUnion_le
      _ = (Zblocks L).card * tau L := by
          rw [Finset.sum_congr rfl hcardB, Finset.sum_const, smul_eq_mul]
  have hLne : L ≠ ∅ := by
    intro h
    apply hL.not_packs
    rw [h]
    exact c517_packs_empty
  obtain ⟨A0, hA0⟩ := Finset.nonempty_iff_ne_empty.2 hLne
  have hA0ne : A0.Nonempty := Finset.nonempty_iff_ne_empty.2
    (fun h => empty_not_mem_of_ne hL.clutter hL.ne_single (h ▸ hA0))
  obtain ⟨u0, hu0⟩ := hA0ne
  obtain ⟨K0, hK0, -⟩ := hcov u0 (subset_ground hA0 hu0)
  obtain ⟨a, haK, b, hbK, hab, hba, hcard⟩ := c517_block_pair hL hK0
  obtain ⟨-, -, q0, hload0, hv0⟩ := c517_pack_pair hL hab hba hcard
  have ha : a ∈ ground L := hab.1
  have hb : b ∈ ground L := hab.2.1
  have hne_ab : a ≠ b := fun h => hab.2.2.2 (h ▸ mem_point_self L a)
  have hsum0 : ∑ u ∈ ground L, c517_w a b u = (ground L).card := by
    have h := c517_sum_w hne_ab (ground L)
    simp only [ha, hb, if_true] at h
    omega
  have h3le : 3 * tau L ≤ (ground L).card := by
    have h1 : ∑ A ∈ L, q0 A * A.card = (ground L).card := by
      rw [← c517_load_sum, ← hsum0]
      exact Finset.sum_congr rfl hload0
    calc 3 * tau L = ∑ A ∈ L, q0 A * 3 := by rw [← Finset.sum_mul, hv0, mul_comm]
      _ ≤ ∑ A ∈ L, q0 A * A.card :=
          Finset.sum_le_sum (fun A hA => Nat.mul_le_mul_left _ (claim_5_16 L hL A hA))
      _ = _ := h1
  have htaupos : 0 < tau L := by
    rw [← hcardB K0 hK0]
    exact Finset.card_pos.2 ⟨a, hKB K0 hK0 haK⟩
  have hp3 : (Zblocks L).card = 3 := by
    have h1 : 3 * tau L ≤ (Zblocks L).card * tau L := h3le.trans hgle
    have := Nat.le_of_mul_le_mul_right h1 htaupos
    omega
  have hg3 : (ground L).card ≤ 3 * tau L := by rw [hp3] at hgle; exact hgle
  have huniq : ∀ u ∈ ground L, ∀ K ∈ Zblocks L, ∀ K' ∈ Zblocks L,
      u ∈ Bf K → u ∈ Bf K' → K = K' := by
    have hcnt1 : ∀ u ∈ ground L, 1 ≤ ((Zblocks L).filter (fun K => u ∈ Bf K)).card := by
      intro u hu
      obtain ⟨K, hK, huK⟩ := hcov u hu
      exact Finset.card_pos.2 ⟨K, Finset.mem_filter.2 ⟨hK, huK⟩⟩
    have hsumcnt : ∑ u ∈ ground L, ((Zblocks L).filter (fun K => u ∈ Bf K)).card =
        ∑ K ∈ Zblocks L, (Bf K).card := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun K hK => ?_)
      rw [← Finset.card_filter]
      congr 1
      ext u
      simp only [Finset.mem_filter, and_iff_right_iff_imp]
      exact fun h => blocker_subset_ground (mem_mb.1 (hBfmb K hK)).1 h
    have htot : ∑ u ∈ ground L, (1 : ℕ) =
        ∑ u ∈ ground L, ((Zblocks L).filter (fun K => u ∈ Bf K)).card := by
      rw [hsumcnt, Finset.sum_congr rfl hcardB, Finset.sum_const, Finset.sum_const,
        smul_eq_mul, smul_eq_mul, hp3]
      omega
    have hall := (Finset.sum_eq_sum_iff_of_le hcnt1).1 htot
    intro u hu K hK K' hK' h1 h2
    by_contra hne
    have hc := hall u hu
    have hsub : ({K, K'} : Finset (Finset α)) ⊆ (Zblocks L).filter (fun K => u ∈ Bf K) := by
      intro K'' hK''
      simp only [Finset.mem_insert, Finset.mem_singleton] at hK''
      rcases hK'' with rfl | rfl
      · exact Finset.mem_filter.2 ⟨hK, h1⟩
      · exact Finset.mem_filter.2 ⟨hK', h2⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_pair hne] at this
    omega
  have htwo : ∀ K ∈ Zblocks L, ∃ K' ∈ Zblocks L, K' ≠ K := by
    intro K hK
    by_contra h
    push Not at h
    have hsub : Zblocks L ⊆ {K} := fun K' hK' => Finset.mem_singleton.2 (h K' hK')
    have := Finset.card_le_card hsub
    rw [Finset.card_singleton] at this
    omega
  by_cases hZE : ∃ x ∈ ground L, x ∉ Zset L
  · obtain ⟨x, hx, hxZ⟩ := hZE
    exact c517_caseA hL Bf hBfmb hKB hcov huniq hg3 htwo x hx hxZ
  · push Not at hZE
    exact c517_caseB hL Bf hBfmb hKB hcov huniq hp3 hg3 hZE

end SeymourMFMC.Binary

open SeymourMFMC.Binary in
theorem solution {α : Type*} [DecidableEq α] (L : Finset (Finset α)) (hL : MinCE L) :
    4 ≤ (Zblocks L).card := by
  exact SeymourMFMC.Binary.solution_inner L hL
