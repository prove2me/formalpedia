-- Prove2me | solution 1 for CirclePackingConstants.thirty_six_sixth_cell_alternative
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T02:36:46.497887+00:00
-- url     : https://prove2.me/submissions/e931b669-33e1-4de3-a11d-70f1eaad14fe

import Definitions.hex_6b.hex_35.Def_CirclePackingConstants

set_option autoImplicit false
namespace CirclePackingSixthCells

abbrev Mesh := Fin 7681
abbrev Config := Fin 36 → Mesh × Mesh
def Band (a : Fin 6) (z : Mesh) (lo hi : ℕ) :=
  1280*a.val+lo ≤ z.val ∧ z.val ≤ 1280*a.val+hi
def Inside (q : Config) (a b : Fin 6) (i : Fin 36) :=
  Band a (q i).1 0 1280 ∧ Band b (q i).2 0 1280
def Far (q : Config) := ∀ i j : Fin 36, i≠j →
  (1536:ℤ)^2 < (|((q i).1.val:ℤ)-(q j).1.val|+1)^2 + (|((q i).2.val:ℤ)-(q j).2.val|+1)^2

private def bin (x : Mesh) : Fin 6 := ⟨min (x.val/1280) 5,by omega⟩
private theorem in_bin (z : Mesh) : Band (bin z) z 0 1280 := by
  have hz := z.isLt
  change 1280*min (z.val/1280) 5+0≤z.val ∧ z.val≤1280*min (z.val/1280) 5+1280
  by_cases low : z.val/1280≤5
  · rw [min_eq_left low]
    omega
  · rw [min_eq_right (by omega)]
    omega

private theorem component_gap (x y : ℤ) (hx : |x|≤1280) (hy : |y|≤1280)
    (h : (1536:ℤ)^2 < (|x|+1)^2+(|y|+1)^2) : 847≤|x| := by
  by_contra! small
  have a : (|x|+1)^2 ≤ (847:ℤ)^2 := pow_le_pow_left₀ (by positivity) (by omega) _
  have b : (|y|+1)^2 ≤ (1281:ℤ)^2 := pow_le_pow_left₀ (by positivity) (by omega) _
  omega

private theorem gaps {q : Config} (h : Far q) {a b : Fin 6} {i j : Fin 36} (ne : i≠j)
    (hi : Inside q a b i) (hj : Inside q a b j) :
    847≤|((q i).1.val:ℤ)-(q j).1.val| ∧ 847≤|((q i).2.val:ℤ)-(q j).2.val| := by
  obtain ⟨⟨xl,xh⟩,⟨yl,yh⟩⟩ := hi
  obtain ⟨⟨ul,uh⟩,⟨vl,vh⟩⟩ := hj
  have x : |((q i).1.val:ℤ)-(q j).1.val|≤1280 := abs_le.mpr ⟨by omega,by omega⟩
  have y : |((q i).2.val:ℤ)-(q j).2.val|≤1280 := abs_le.mpr ⟨by omega,by omega⟩
  exact ⟨component_gap _ _ x y (h i j ne),component_gap _ _ y x (by simpa only [add_comm] using h i j ne)⟩

private theorem ordered {q : Config} (h : Far q) {a b : Fin 6} {i j : Fin 36} (ne : i≠j)
    (hi : Inside q a b i) (hj : Inside q a b j) (xorder : (q i).1.val≤(q j).1.val) :
    Band a (q i).1 0 433 ∧ Band a (q j).1 847 1280 ∧
    ((Band b (q i).2 0 433 ∧ Band b (q j).2 847 1280) ∨
     (Band b (q j).2 0 433 ∧ Band b (q i).2 847 1280)) ∧
    ∀ w, Inside q a b w → w=i ∨ w=j := by
  obtain ⟨dx,dy⟩ := gaps h ne hi hj
  have boundsI := hi
  have boundsJ := hj
  obtain ⟨⟨xl,xh⟩,⟨yl,yh⟩⟩ := boundsI
  obtain ⟨⟨ul,uh⟩,⟨vl,vh⟩⟩ := boundsJ
  rw [abs_of_nonpos (by omega)] at dx
  refine ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩,?_,?_⟩
  · rcases le_total (q i).2.val (q j).2.val with le | ge
    · rw [abs_of_nonpos (by omega)] at dy
      exact Or.inl ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩⟩
    · rw [abs_of_nonneg (by omega)] at dy
      exact Or.inr ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩⟩
  · intro w hw
    by_contra! hn
    have wi := (gaps h hn.1 hw hi).1
    have wj := (gaps h hn.2 hw hj).1
    obtain ⟨⟨wl,wh⟩,_⟩ := hw
    by_cases low : (q w).1.val ≤ 1280*a.val+640
    · have ab : |((q w).1.val:ℤ)-(q i).1.val|≤640 := abs_le.mpr ⟨by omega,by omega⟩
      omega
    · have ab : |((q w).1.val:ℤ)-(q j).1.val|≤640 := abs_le.mpr ⟨by omega,by omega⟩
      omega

end CirclePackingSixthCells

open CirclePackingSixthCells in
theorem solution (q : Fin 36 → Fin 7681 × Fin 7681)
    (h : ∀ i j : Fin 36, i≠j → (1536:ℤ)^2 <
      (|((q i).1.val:ℤ)-(q j).1.val|+1)^2 + (|((q i).2.val:ℤ)-(q j).2.val|+1)^2) :
    let band (a : Fin 6) (z : Fin 7681) (lo hi : ℕ) := 1280*a.val+lo≤z.val ∧ z.val≤1280*a.val+hi
    (∃ e : (Fin 6 × Fin 6) ≃ Fin 36, ∀ a b : Fin 6,
      band a (q (e (a,b))).1 0 1280 ∧ band b (q (e (a,b))).2 0 1280) ∨
    ∃ (a b : Fin 6) (i j : Fin 36), i≠j ∧ band a (q i).1 0 433 ∧ band a (q j).1 847 1280 ∧
      ((band b (q i).2 0 433 ∧ band b (q j).2 847 1280) ∨
       (band b (q j).2 0 433 ∧ band b (q i).2 847 1280)) ∧
      ∀ w, band a (q w).1 0 1280 ∧ band b (q w).2 0 1280 → w=i ∨ w=j := by
  classical
  dsimp only
  let loc (i : Fin 36) := (bin (q i).1,bin (q i).2)
  have here (i : Fin 36) : Inside q (loc i).1 (loc i).2 i := ⟨in_bin _,in_bin _⟩
  by_cases inj : Function.Injective loc
  · left
    let e := Equiv.ofBijective loc ((Fintype.bijective_iff_injective_and_card loc).2 ⟨inj,by decide⟩)
    refine ⟨e.symm,?_⟩
    intro a b
    have identity : loc (e.symm (a,b))=(a,b) := e.apply_symm_apply _
    have inside := here (e.symm (a,b))
    rw [identity] at inside
    exact inside
  · right
    unfold Function.Injective at inj
    push_neg at inj
    obtain ⟨i,j,equal,ne⟩ := inj
    have hi := here i
    have hj := here j
    rw [←equal] at hj
    rcases le_total (q i).1.val (q j).1.val with le | ge
    · exact ⟨(loc i).1,(loc i).2,i,j,ne,ordered h ne hi hj le⟩
    · exact ⟨(loc i).1,(loc i).2,j,i,ne.symm,ordered h ne.symm hj hi ge⟩
