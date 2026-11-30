-- Prove2me | solution 1 for CirclePackingConstants.thirty_six_box_grid_localization_certificate
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T00:40:50.673112+00:00
-- url     : https://prove2.me/submissions/a9d49e36-f21a-40a8-99c4-7350962769fe
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_e4.hex_4c.Thm_CirclePackingConstants_thirty_six_mesh_half_strip_exclusion
import Theorems.hex_73.hex_f5.Thm_CirclePackingConstants_thirty_six_regular_eighth_tiles_localize

set_option autoImplicit false

namespace CirclePackingEighthCover

abbrev Mesh := Fin 7681
abbrev Configuration := Fin 36 → Mesh × Mesh

def bin (x : Mesh) : ℕ := min (x.val / 960) 7
def tile (a : Fin 6) : ℕ := 3*a.val/2

theorem bin_bounds (x : Mesh) :
    960 * (bin x : ℤ) ≤ x.val ∧ (x.val : ℤ) ≤ 960 * ((bin x : ℤ)+1) := by
  have hx := x.isLt
  unfold bin
  omega

theorem tile_injective : Function.Injective tile := by
  intro a b hab
  apply Fin.ext
  unfold tile at hab
  omega

def sep (q : Configuration) :=
  ∀ i j : Fin 36, i ≠ j →
    (1536:ℤ)^2 < (|(q i).1.val-((q j).1.val:ℤ)|+1)^2 +
      (|(q i).2.val-((q j).2.val:ℤ)|+1)^2

def occupied (q : Configuration) (x y : ℕ) :=
  ∃ i, bin (q i).1=x ∧ bin (q i).2=y

theorem different_tiles {q : Configuration} (hs : sep q) :
    Function.Injective (fun i => (bin (q i).1,bin (q i).2)) := by
  intro i j h
  by_contra hn
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  change bin (q i).1 = bin (q j).1 at hx
  change bin (q i).2 = bin (q j).2 at hy
  have h₁ := bin_bounds (q i).1
  have h₂ := bin_bounds (q j).1
  have h₃ := bin_bounds (q i).2
  have h₄ := bin_bounds (q j).2
  rw [hx] at h₁
  rw [hy] at h₃
  have xb : |(q i).1.val - ((q j).1.val:ℤ)| ≤ 960 := by
    apply abs_le.mpr; constructor <;> omega
  have yb : |(q i).2.val - ((q j).2.val:ℤ)| ≤ 960 := by
    apply abs_le.mpr; constructor <;> omega
  have xx : (|(q i).1.val - ((q j).1.val:ℤ)|+1)^2 ≤ 961^2 :=
    pow_le_pow_left₀ (by positivity) (by omega) _
  have yy : (|(q i).2.val - ((q j).2.val:ℤ)|+1)^2 ≤ 961^2 :=
    pow_le_pow_left₀ (by positivity) (by omega) _
  have hfar := hs i j hn
  omega

/-- A global proof of the occupancy pattern at this one resolution suffices
for the strict, two-coordinate certificate used by the original mission leaf. -/
theorem neighborhood_of_eighth_occupancy (q : Configuration) (hs : sep q)
    (hocc : ∀ a b : Fin 6, occupied q (tile a) (tile b)) :
    ∃ f : Fin 6 × Fin 6 ↪ Fin 36, ∀ a b : Fin 6,
      |(q (f (a,b))).1.val - 1536 * (a.val:ℤ)| < 128 ∧
      |(q (f (a,b))).2.val - 1536 * (b.val:ℤ)| < 128 := by
  classical
  let pick (u : Fin 6 × Fin 6) := Classical.choose (hocc u.1 u.2)
  have info (u : Fin 6 × Fin 6) :
      bin (q (pick u)).1=tile u.1 ∧ bin (q (pick u)).2=tile u.2 :=
    Classical.choose_spec (hocc u.1 u.2)
  have hinj : Function.Injective pick := by
    intro u v he
    apply Prod.ext
    · apply tile_injective
      rw [←(info u).1,←(info v).1,he]
    · apply tile_injective
      rw [←(info u).2,←(info v).2,he]
  let f : Fin 6 × Fin 6 ↪ Fin 36 := ⟨pick,hinj⟩
  let v (a b : Fin 6) : ℤ × ℤ := ((q (pick (a,b))).1.val,(q (pick (a,b))).2.val)
  refine ⟨f,?_⟩
  apply CirclePackingConstants.thirty_six_regular_eighth_tiles_localize v
  · intro a b
    have hx := bin_bounds (q (pick (a,b))).1
    have hy := bin_bounds (q (pick (a,b))).2
    rw [(info (a,b)).1] at hx
    rw [(info (a,b)).2] at hy
    exact ⟨hx.1,hx.2,hy.1,hy.2⟩
  · intro a b c d hne
    apply hs
    intro he
    have hp := hinj he
    rcases hne with h | h
    · exact h (congrArg Prod.fst hp)
    · exact h (congrArg Prod.snd hp)

def flip (s : Bool) (x : Mesh) : Mesh :=
  if s then ⟨7680-x.val,by omega⟩ else x

theorem flip_dist (s : Bool) (x y : Mesh) :
    |((flip s x).val:ℤ)-(flip s y).val| = |(x.val:ℤ)-y.val| := by
  cases s
  · rfl
  · have hx := x.isLt
    have hy := y.isLt
    simp only [flip,if_true]
    rw [show ((7680-x.val:ℕ):ℤ)-((7680-y.val:ℕ):ℤ) = -((x.val:ℤ)-y.val) by omega,
      abs_neg]

def mirror (q : Configuration) (sx sy : Bool) : Configuration :=
  fun i => (flip sx (q i).1,flip sy (q i).2)
def transpose (q : Configuration) : Configuration := fun i => ((q i).2,(q i).1)

theorem mirror_sep {q : Configuration} (h : sep q) (sx sy : Bool) : sep (mirror q sx sy) := by
  intro i j hn
  simpa only [mirror,flip_dist] using h i j hn

theorem transpose_sep {q : Configuration} (h : sep q) : sep (transpose q) := by
  intro i j hn
  simpa only [transpose,add_comm] using h i j hn

def gapFree : Prop :=
  ∀ q : Configuration, sep q → ∀ i : Fin 36,
    ¬ (1920 ≤ (q i).1.val ∧ (q i).1.val ≤ 2880 ∧ (q i).2.val ≤ 3840)

theorem good_bin_of_gap {q : Configuration} (h : sep q) (g : gapFree) (i : Fin 36) :
    bin (q i).1 ≠ 2 ∧ bin (q i).1 ≠ 5 := by
  let x := (q i).1
  let y := (q i).2
  have hx := x.isLt
  have hy := y.isLt
  have hn := g (mirror q (decide (3840<x.val)) (decide (3840<y.val)))
    (mirror_sep h _ _) i
  change ¬(1920 ≤ (flip (decide (3840<x.val)) x).val ∧
    (flip (decide (3840<x.val)) x).val ≤ 2880 ∧
    (flip (decide (3840<y.val)) y).val ≤ 3840) at hn
  change bin x ≠ 2 ∧ bin x ≠ 5
  unfold bin
  by_cases hX : 3840<x.val <;> by_cases hY : 3840<y.val <;>
    simp [flip,hX,hY] at hn <;> omega

def rank (x : Mesh) : Fin 6 :=
  let k := bin x
  ⟨if k ≤ 1 then k else if k ≤ 4 then k-1 else k-2,by
    have hk : k≤7 := min_le_right _ _
    split <;> (try split) <;> omega⟩

theorem tile_rank (x : Mesh) (h : bin x ≠ 2 ∧ bin x ≠ 5) : tile (rank x)=bin x := by
  have hk : bin x ≤ 7 := min_le_right _ _
  unfold tile rank
  dsimp only
  split <;> (try split) <;> omega

/-- A single forbidden rectangle suffices to identify all 36 occupied tiles.
Its four consecutive eighth-height subrectangles give four finite tests. -/
theorem occupancy_of_gap (g : gapFree) (q : Configuration) (h : sep q) :
    ∀ a b : Fin 6, occupied q (tile a) (tile b) := by
  let index (i : Fin 36) : Fin 6 × Fin 6 := (rank (q i).1,rank (q i).2)
  have xx (i : Fin 36) : tile (index i).1=bin (q i).1 :=
    tile_rank _ (good_bin_of_gap h g i)
  have yy (i : Fin 36) : tile (index i).2=bin (q i).2 :=
    tile_rank _ (good_bin_of_gap (transpose_sep h) g i)
  have hinj : Function.Injective index := by
    intro i j e
    apply different_tiles h
    apply Prod.ext
    · exact (xx i).symm.trans ((congrArg (fun u : Fin 6 × Fin 6 => tile u.1) e).trans (xx j))
    · exact (yy i).symm.trans ((congrArg (fun u : Fin 6 × Fin 6 => tile u.2) e).trans (yy j))
  have onto := ((Fintype.bijective_iff_injective_and_card index).2 ⟨hinj,by decide⟩).2
  intro a b
  obtain ⟨i,hi⟩ := onto (a,b)
  refine ⟨i,?_,?_⟩
  · rw [←xx i,hi]
  · rw [←yy i,hi]

end CirclePackingEighthCover

theorem solution :
    ∃ m : ℕ, 0 < m ∧
      ∀ q : Fin 36 → Fin (60 * m + 1) × Fin (60 * m + 1),
        (∃ i, (q i).1.val = 0) →
        (∃ i, (q i).2.val = 0) →
        ((∃ i, (q i).1.val = 60 * m) ∨ (∃ i, (q i).2.val = 60 * m)) →
        (∀ i j, i ≠ j →
          (12 * (m : ℤ)) ^ 2 <
            (|(q i).1.val - ((q j).1.val : ℤ)| + 1) ^ 2 +
            (|(q i).2.val - ((q j).2.val : ℤ)| + 1) ^ 2) →
        ∃ f : Fin 6 × Fin 6 ↪ Fin 36, ∀ a b : Fin 6,
          |(q (f (a, b))).1.val - 12 * (m : ℤ) * a.val| < (m : ℤ) ∧
          |(q (f (a, b))).2.val - 12 * (m : ℤ) * b.val| < (m : ℤ)  := by
  refine ⟨128, by decide, ?_⟩
  intro q _ _ _ h
  have hs : CirclePackingEighthCover.sep q := h
  have gap : CirclePackingEighthCover.gapFree := by
    intro p hp i
    exact CirclePackingConstants.thirty_six_mesh_half_strip_exclusion p hp i
  exact CirclePackingEighthCover.neighborhood_of_eighth_occupancy q hs
    (CirclePackingEighthCover.occupancy_of_gap gap q hs)
