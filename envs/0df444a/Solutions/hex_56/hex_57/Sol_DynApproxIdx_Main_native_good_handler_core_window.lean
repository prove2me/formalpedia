-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_handler_core_window
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pcharalampo
-- created : 2026-12-15T22:25:44.093639+00:00
-- url     : https://prove2.me/submissions/bb4b84aa-07d1-4686-8bcb-0d5e88442238
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_78.hex_fb.Thm_DynApproxIdx_Main_local_window_handlers
import Theorems.hex_78.hex_13.Thm_DynApproxIdx_Main_IndexGeometry_maxLen_le_three_scale
import Theorems.hex_7b.hex_fb.Thm_DynApproxIdx_Main_native_count_cells_by_frame

open DynBrooks DynApproxIdx.Main
open DynApproxIdx.Main.FixedScaleDispatch (overhead widthD Result charge)
open DynApproxIdx.Main.NativeRejectedHardQuery (gateTime)
open DynApproxIdx.Main.NativeDirectFixedScaleInvariant (Image Invariant)
open DynApproxIdx.Main.NativeGoodPathSupport (combined)
open DynApproxIdx.Main.NativeGoodHandlerCoreWindow (Step)
open MeasureTheory

namespace WindowAssembly

/-- An operation can have its own exceptional tapes. No measurability or
independence of these sets is needed for the lifetime bound. -/
private theorem lifetime {w N s : ℕ} (b : ℝ) (hs : 2 ≤ s) (hN : N ≤ 4*s)
    (fault : ℕ → Set (ℕ → BitVec w))
    (hf : ∀ i < N, coinMeasure w (fault i) ≤ ENNReal.ofReal ((s : ℝ)^(-(b+3)))) :
    coinMeasure w (⋃ i ∈ Finset.range N, fault i) ≤ ENNReal.ofReal ((s : ℝ)^(-b)) := by
  have sp : 0 < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  have size : (N : ℝ) ≤ (s : ℝ) ^ 3 := by
    have h : 4 ≤ s^2 := by nlinarith
    have hn : N ≤ s^3 := hN.trans (by rw [pow_succ]; exact Nat.mul_le_mul_right s h)
    exact_mod_cast hn
  calc
    _ ≤ ∑ i ∈ Finset.range N, coinMeasure w (fault i) :=
      measure_biUnion_finset_le (μ := coinMeasure w) (Finset.range N) fault
    _ ≤ ∑ _i ∈ Finset.range N, ENNReal.ofReal ((s : ℝ)^(-(b+3))) :=
      Finset.sum_le_sum fun i hi => hf i (Finset.mem_range.mp hi)
    _ = ENNReal.ofReal ((N : ℝ) * (s : ℝ)^(-(b+3))) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ (s : ℝ)^3 * (s : ℝ)^(-(b+3)) :=
          mul_le_mul_of_nonneg_right size (Real.rpow_nonneg sp.le _)
        _ = (s : ℝ)^(-b) := by
          rw [← Real.rpow_natCast (s : ℝ) 3, ← Real.rpow_add sp]
          congr 1
          norm_num

private theorem scale {c : ℝ} {k s : ℕ} (hc : 1 < c) (hk : 1 ≤ k) (hks : 2^k ≤ s) :
    1 ≤ Real.logb 2 s ∧ 1 ≤ c^k * (Real.logb 2 s)^k / (Nat.factorial k : ℝ) := by
  have sp : 0 < (s : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by positivity : 0 < 2^k) hks)
  have hL : (k : ℝ) ≤ Real.logb 2 s := by
    apply (Real.le_logb_iff_rpow_le (by norm_num : (1:ℝ) < 2) sp).2
    rw [Real.rpow_natCast]
    exact_mod_cast hks
  have h1 : (1 : ℝ) ≤ Real.logb 2 s := le_trans (by exact_mod_cast hk) hL
  refine ⟨h1, (one_le_div (by exact_mod_cast Nat.factorial_pos k : (0:ℝ) < k.factorial)).2 ?_⟩
  calc
    (k.factorial : ℝ) ≤ (k : ℝ)^k := by exact_mod_cast Nat.factorial_le_pow k
    _ ≤ (Real.logb 2 s)^k := pow_le_pow_left₀ (by positivity) hL k
    _ ≤ _ := le_mul_of_one_le_left (pow_nonneg (by linarith) _) (one_le_pow₀ hc.le)

private theorem addCells {x y : ℕ∞} {a b : ℝ} {n : ℕ}
    (hx : LeReal x a) (hy : y ≤ x + (n : ℕ∞)) (hb : a + n ≤ b) :
    LeReal y b := by
  obtain ⟨m, hm, ha⟩ := hx
  rw [hm, ← Nat.cast_add] at hy
  lift y to ℕ using ne_top_of_le_ne_top (ENat.natCast_ne_top _) hy
  refine ⟨y, rfl, le_trans ?_ hb⟩
  have hmn : y ≤ m + n := by exact_mod_cast hy
  exact le_trans (by exact_mod_cast hmn : (y : ℝ) ≤ ↑m + ↑n) (add_le_add_left ha _)

/-- The residual dispatcher leaves the heap intact, even though its
registers need not agree with the incoming ones. -/
private theorem registers {w e upd hard k i : ℕ} {o : Op} {T : List ℕ}
    {v u : Config w} (hr : Result e upd hard o k i T [] (feed v o.words) u)
    (hn : ∀ κ P, o = .qry κ P → directCount k T.length P.length κ = none) :
    usedCells u ≤ usedCells v + (128 : ℕ∞) := by
  have h : ∀ j, 128 ≤ j → u.mem j = v.mem j := by
    have hbody := hr.2.2.2
    cases o with
    | ins p x => exact hbody.2.2.2.2.2
    | del p => exact hbody.2.2.2.2
    | qry κ P =>
      simp only [hn κ P rfl] at hbody
      exact hbody.2.2.2.2
  have frame := native_count_cells_by_frame.1 w v.mem u.mem Set.univ (Finset.range 128)
    (fun j hj => h j (Nat.le_of_not_gt (fun hlt => hj (Finset.mem_range.mpr hlt))))
  simpa only [NativeCellCountFrame.cellsIn, Set.mem_univ, true_and, Finset.card_range,
    Nat.cast_ofNat, usedCells] using frame


private theorem charges {σ : List Op} {i k : ℕ} {o : Op}
    (ho : σ[i]? = some o)
    (hn : ∀ κ P, o = .qry κ P → directCount k (textAt σ i).length P.length κ = none) :
    (charge k (textAt σ i).length o : ℝ) ≤ queryCharge k σ i := by
  cases o with
  | ins p x => simp [charge, queryCharge, ho]
  | del p => simp [charge, queryCharge, ho]
  | qry κ P =>
    have hd := hn κ P rfl
    cases κ <;> simp [charge, queryCharge, ho, hd]

/-- Enlarging the exceptional set only weakens the permitted postcondition.
The very same machine trace still witnesses a step. -/
private theorem relax {w : ℕ} {R : Program} {η : ℕ → BitVec w}
    {img : Image w} {σ : List Op} {k entry sc M X E N C i : ℕ} {T : List ℕ}
    {o : Op} {r : Config w → Prop} {z : Config w} {b₁ b₂ g₁ g₂ : Prop}
    {S₁ S₂ B₁ B₂ : ℝ} (hb : b₁ → b₂) (hg : g₂ → g₁)
    (hs : S₁ ≤ S₂) (ht : B₁ ≤ B₂)
    (h : Step R η (Invariant (combined img b₁ sc M X E N C) σ k entry)
      b₁ g₁ r i k T o S₁ B₁ z) :
    Step R η (Invariant (combined img b₂ sc M X E N C) σ k entry)
      b₂ g₂ r i k T o S₂ B₂ z := by
  obtain ⟨t, hpre, hspace, hout⟩ := h
  refine ⟨t, hpre, ?_, ?_⟩
  · intro j hj
    obtain ⟨m, hm, ha⟩ := hspace j hj
    exact ⟨m, hm, ha.trans hs⟩
  · rcases hout with ⟨out, hdone, ⟨pc, inp, hdr, mem⟩, heq, ok, htime⟩ | ⟨bad, heq, re⟩
    · refine Or.inl ⟨out, hdone, ⟨pc, inp, hdr, ?_⟩, heq, ok, fun g => (htime (hg g)).trans ht⟩
      rcases mem with live | ⟨bad, fb⟩
      · exact Or.inl live
      · exact Or.inr ⟨hb bad, fb⟩
    · exact Or.inr ⟨hb bad, heq, re⟩

/-- The extra constant pays for the two windows, the dispatcher and the gate.
Only the residual query's pattern length is charged to its query term. -/
private theorem padTime {A B F H q t : ℝ} (hF : 1 ≤ F) (hH : 1 ≤ H)
    (hB : (overhead : ℝ) + gateTime + 4 ≤ B)
    (ht : 0 ≤ t) (htq : t ≤ q) :
    A * (F + q) * H ≤ (A + B) * (F + q) * H - (overhead + 4*t : ℝ) - gateTime := by
  have b0 : 0 ≤ B := by linarith [Nat.cast_nonneg (α := ℝ) overhead, Nat.cast_nonneg (α := ℝ) gateTime]
  have h4 : 4 ≤ B := by linarith [Nat.cast_nonneg (α := ℝ) overhead, Nat.cast_nonneg (α := ℝ) gateTime]
  have h1 := le_mul_of_one_le_right b0 hF
  have h2 := mul_le_mul h4 htq ht b0
  have h3 := le_mul_of_one_le_right (mul_nonneg b0 (by linarith : 0 ≤ F + q)) hH
  linarith only [h1, h2, h3, hB]


private theorem assemble {c a A : ℝ} {e levels power d : ℕ} {edit query : ℕ → Program}
    (hc : 1 < c) (h : LocalWindowHandlers.Local c e (a+3) levels power edit query A d)
    (d₀ C₀ : ℕ) :
    ∃ (K : ℝ) (D : ℕ),
      NativeGoodHandlerCoreWindow.HandlerRealizes c e a levels power d₀ C₀ edit query K D := by
  obtain ⟨hA, localRun⟩ := h
  let B : ℝ := (C₀ : ℝ) + overhead + gateTime + 160
  let D := d + d₀ + 8*(widthD+1) + NativeFallbackFits.fallbackWidth
  have b0 : 0 ≤ B := by unfold B; positivity
  have bC : (C₀ : ℝ) ≤ B := by unfold B; linarith [Nat.cast_nonneg (α := ℝ) overhead, Nat.cast_nonneg (α := ℝ) gateTime]
  have bt : (overhead : ℝ) + gateTime + 160 ≤ B := by unfold B; linarith [Nat.cast_nonneg (α := ℝ) C₀]
  have bo := Nat.cast_nonneg (α := ℝ) overhead
  have bg := Nat.cast_nonneg (α := ℝ) gateTime
  refine ⟨A+B, D, add_pos_of_pos_of_nonneg hA b0, ?_, ?_, ?_, by linarith, ?_⟩
  · unfold D; omega
  · unfold D; omega
  · unfold D; omega
  intro k hk s σ hσ w hw
  have hd : d ≤ D := by unfold D; omega
  obtain ⟨X,E,C,fault,img,ledger,hC,tail,stable,init,flag,act⟩ :=
    localRun k hk s σ hσ w ((Nat.mul_le_mul_right _ hd).trans hw)
  let L := Real.logb 2 s
  let F := c^k * L^k / (Nat.factorial k : ℝ)
  let S := A * s * F * L^e
  let S' := (A+B) * s * F * L^e
  let U := ⋃ i ∈ Finset.range σ.length, fault i
  have hks : 2^k ≤ s := hσ.2.1
  have hklt := (show k < 2 ^ k from Nat.lt_two_pow_self).trans_le hks
  have hs : 2 ≤ s := by omega
  have hs1 : (1:ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
  obtain ⟨hL,hF⟩ := scale hc hk hks
  have hH : 1 ≤ L^e := one_le_pow₀ hL
  have room : S + B*s ≤ S' := by
    have hh := le_mul_of_one_le_right
      (mul_nonneg b0 (Nat.cast_nonneg s)) (one_le_mul_of_one_le_of_one_le hF hH)
    unfold S S'
    change B * (s : ℝ) ≤ B * (s : ℝ) * (F * L^e) at hh
    linarith only [hh]
  have extra := le_mul_of_one_le_right b0 hs1
  have mono : S ≤ S' := by linarith only [room, extra, b0]
  have time1 : A+B ≤ (A+B)*L^e := le_mul_of_one_le_right (by linarith) hH
  have time2 := le_mul_of_one_le_right (show 0 ≤ (A+B)*L^e by linarith) hF
  have s0 : 0 ≤ S := mul_nonneg (mul_nonneg (mul_nonneg hA.le (Nat.cast_nonneg s))
    (zero_le_one.trans hF)) (zero_le_one.trans hH)
  refine ⟨?_, ?_, ?_, X, E, C, Uᶜ, img, ?_, hC, ?_, stable, init, flag, ?_⟩
  · exact (mul_le_mul_of_nonneg_right bC (Nat.cast_nonneg s)).trans
      ((le_add_of_nonneg_left s0).trans room)
  · linarith only [time1, hA, bt, bg, bo]
  · change (overhead : ℝ) + 4 ≤ (A+B) * L^e * F
    change (A+B) * L^e ≤ (A+B) * L^e * F at time2
    linarith only [time1, time2, hA, bt, bg]
  · have hM : maxLen k σ + k + 1 ≤ 4*s :=
      by
        have hm := IndexGeometry.maxLen_le_three_scale k s σ hσ
        omega
    have win : ((129 + X + σ.length*E + 2*(maxLen k σ+k+1) + 8+C : ℕ) : ℝ) ≤
        ((X+σ.length*E+C : ℕ) : ℝ) + 160*(s:ℝ) := by
      exact_mod_cast (show 129 + X + σ.length*E + 2*(maxLen k σ+k+1) + 8+C ≤
        (X+σ.length*E+C) + 160*s by omega)
    exact win.trans ((add_le_add ledger (mul_le_mul_of_nonneg_right
      (by linarith only [bt, bo, bg] : (160:ℝ) ≤ B) (Nat.cast_nonneg s))).trans room)
  · rw [compl_compl]
    exact lifetime a hs hσ.2.2.1 fault tail
  · intro η i o v ho hv himg
    obtain ⟨hvspace, step⟩ := act η i o v ho ⟨hv.1, hv.2.1, hv.2.2.1, himg⟩
    change LeReal (usedCells v) S at hvspace
    refine ⟨addCells (n := overhead) hvspace le_rfl ?_, ?_⟩
    · change S + (overhead : ℝ) ≤ S'
      linarith only [room, extra, bt, bg]
    intro u hu hn
    have mem := registers hu.1 hn
    refine ⟨addCells (n := 128 + gateTime) hvspace ?_ ?_, ?_⟩
    · rw [Nat.cast_add, Nat.cast_ofNat, ← add_assoc]
      exact add_le_add_left mem _
    · change S + ((128 + gateTime : ℕ) : ℝ) ≤ S'
      push_cast
      linarith only [room, extra, bt, bo]
    intro z hz
    have hi : i < σ.length := (List.getElem?_eq_some_iff.mp ho).choose
    have inside : η ∈ fault i → η ∈ U := fun hmem =>
      Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr hi, hmem⟩⟩
    refine relax (fun hbad hgood => hgood (inside hbad))
      (fun hgood hbad => hgood (inside hbad)) mono ?_ (step u hu.1 hu.2.1 hn z hz)
    exact padTime hF hH (by linarith only [bt]) (Nat.cast_nonneg _) (charges ho hn)

end WindowAssembly

theorem solution : NativeGoodHandlerCoreWindow.Spec := by
  obtain ⟨c,hc,e,H⟩ := local_window_handlers
  refine ⟨c,hc,e,?_⟩
  intro b hb
  obtain ⟨levels,power,edit,query,A,d,h⟩ := H (b+3) (by linarith)
  refine ⟨levels,power,?_⟩
  intro d₀ C₀ _
  exact ⟨edit,query,WindowAssembly.assemble hc h d₀ C₀⟩
