-- Prove2me | solution 1 for PPSLattice.GarbRows.oracleChallengeWord_ideal_marked_row
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-09T02:17:46.237901+00:00
-- url     : https://prove2.me/submissions/f426b0df-a613-4cd2-8e32-ba203968e6c1

import Definitions.hex_52.hex_95.Def_PPSLattice_PointAndPermuteIdealChallenge
open QAlgorithms.Complexity PPSLattice PPSLattice.GarbRows
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace BeyondDS

private theorem untupAux_consField (w cur rest : Str) :
    untupAux cur (selfDelim w ++ rest) = (cur.reverse ++ w) :: untupAux [] rest := by
  induction w generalizing cur with
  | nil => simp [selfDelim, untupAux]
  | cons b w ih =>
    change untupAux cur (b :: b :: (selfDelim w ++ rest)) = _
    simpa [untupAux, List.append_assoc] using ih (b :: cur)

@[simp] theorem untup_tup_checked (fields : List Str) : untup (tup fields) = fields := by
  unfold untup
  induction fields with
  | nil => rfl
  | cons w fields ih =>
    change untupAux [] (selfDelim w ++ tup fields) = w :: fields
    rw [untupAux_consField, ih]
    rfl

@[simp] theorem decNat_encNat_checked (n : ℕ) : decNat (encNat n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [decNat, encNat]

end BeyondDS

namespace PPSLattice.UniformCoins

theorem map_equiv {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (e : α ≃ β) : (PMF.uniformOfFintype α).map e = PMF.uniformOfFintype β := by
  classical
  ext b
  rw [PMF.map_apply, PMF.uniformOfFintype_apply, ← Fintype.card_congr e]
  rw [tsum_eq_single (e.symm b)]
  · simp [PMF.uniformOfFintype_apply]
  · intro a ha
    have hb : b ≠ e a := by
      intro h
      exact ha ((e.eq_symm_apply).mpr h.symm)
    simp [hb]

end PPSLattice.UniformCoins


namespace PPSLattice.GarbRows

theorem padAddress_inj {a b : Str} {g h : ℕ} {r s : Row} {p q : Bool}
    (e : padAddress a g r p = padAddress b h s q) : a = b ∧ g = h ∧ r = s ∧ p = q := by
  have z := congrArg BeyondDS.untup e
  have harg : a = b ∧ encNat g = encNat h ∧ r.1 = s.1 ∧ r.2 = s.2 ∧ p = q := by
    simpa [padAddress] using z
  obtain ⟨rfl, hg, hfst, hsnd, rfl⟩ := harg
  have hg' : g = h := by simpa using congrArg BeyondDS.decNat hg
  exact ⟨rfl,hg', Prod.ext hfst hsnd,rfl⟩

theorem xorLabel_cancel {n : ℕ} (a b : Label n) : xorLabel (xorLabel a b) b = a := by
  funext i
  cases ha : a i <;> cases hb : b i <;> simp [xorLabel,ha,hb]

def xorEquiv {n : ℕ} (mask : Label n) : Label n ≃ Label n where
  toFun a := xorLabel a mask
  invFun a := xorLabel a mask
  left_inv a := xorLabel_cancel a mask
  right_inv a := xorLabel_cancel a mask

theorem uniform_replacement_cell {n : ℕ} (plaintext other : Label n) :
    (PMF.uniformOfFintype (Label n)).map (fun pad => xorLabel plaintext (xorLabel pad other)) =
      PMF.uniformOfFintype (Label n) := by
  let e := (xorEquiv other).trans (xorEquiv plaintext)
  have he (x : Label n) : xorLabel plaintext (xorLabel x other) = e x := by
    funext i
    cases h₁ : plaintext i <;> cases h₂ : other i <;> cases h₃ : x i <;>
      simp [xorLabel,xorEquiv,e,h₁,h₂,h₃]
  simpa only [he] using UniformCoins.map_equiv e

private theorem rank_bound (r : Row) : rowNumber r < 4 := by
  rcases r with ⟨a,b⟩
  cases a <;> cases b <;> decide

private theorem rank_injective (r q : Row) (h : rowNumber r = rowNumber q) : r=q := by
  rcases r with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [rowNumber]

theorem cellNumber_inj {i j : ℕ} {r q : Row} (h : cellNumber i r = cellNumber j q) :
    i=j ∧ r=q := by
  have hr := rank_bound r
  have hq := rank_bound q
  unfold cellNumber at h
  have hi : i=j := by omega
  exact ⟨hi,rank_injective r q (by omega)⟩

theorem addressedPad_update_of_ne {n : ℕ} (F : PRFFunction n) (K : ℕ → WireKeys n)
    (j : ℕ) (hidden : Bool) (O : Str → Label (n+1)) (target : Str) (v : Label (n+1))
    (w : ℕ) (side : Bool) (address : Str) (h : address ≠ target) :
    addressedPad F K j hidden (Function.update O target v) w side address =
      addressedPad F K j hidden O w side address := by
  simp [addressedPad, Function.update_of_ne h]

theorem realOracleRow_update_of_address_ne {n : ℕ} (F : PRFFunction n) (nonce : Str)
    (K : ℕ → WireKeys n) (j : ℕ) (hidden : Bool) (O : Str → Label (n+1))
    (target : Str) (v : Label (n+1)) (base i : ℕ) (g : FixedTopology.Gate) (r : Row)
    (hLeft : padAddress nonce i r false ≠ target)
    (hRight : padAddress nonce i r true ≠ target) :
    realOracleRow F nonce K j hidden (Function.update O target v) base i g r =
      realOracleRow F nonce K j hidden O base i g r := by
  unfold realOracleRow
  dsimp only
  rw [addressedPad_update_of_ne _ _ _ _ _ _ _ _ _ _ hLeft,
    addressedPad_update_of_ne _ _ _ _ _ _ _ _ _ _ hRight]

/-- Address separation can use the nonce, gate number, or table row. -/
theorem realOracleRow_update_of_row_ne {n : ℕ} (F : PRFFunction n) (nonce markedNonce : Str)
    (K : ℕ → WireKeys n) (j : ℕ) (hidden : Bool) (O : Str → Label (n+1))
    (base i k : ℕ) (g : FixedTopology.Gate) (r markedRow : Row) (port : Bool) (v : Label (n+1))
    (hne : nonce ≠ markedNonce ∨ i ≠ k ∨ r ≠ markedRow) :
    realOracleRow F nonce K j hidden (Function.update O (padAddress markedNonce k markedRow port) v)
      base i g r = realOracleRow F nonce K j hidden O base i g r := by
  have separated (p : Bool) : padAddress nonce i r p ≠ padAddress markedNonce k markedRow port := by
    intro he
    obtain ⟨hNonce, hGate, hRow, _⟩ := padAddress_inj he
    rcases hne with h | h | h
    · exact h hNonce
    · exact h hGate
    · exact h hRow
  exact realOracleRow_update_of_address_ne F nonce K j hidden O _ v base i g r
    (separated false) (separated true)

theorem oracleHybridTable_update_of_row_ne {n : ℕ} (F : PRFFunction n) (nonce : Str)
    (K : ℕ → WireKeys n) (start : Str) (gs : List FixedTopology.Gate) (j : ℕ)
    (hidden : Bool) (O : Str → Label (n+1)) (cut : ℕ) (i k : Fin gs.length)
    (randomRows : Table (n+1)) (r markedRow : Row) (port : Bool) (v : Label (n+1))
    (hne : i ≠ k ∨ r ≠ markedRow) :
    oracleHybridTable F nonce K start gs j hidden
      (Function.update O (padAddress nonce k.val markedRow port) v) cut i randomRows r =
      oracleHybridTable F nonce K start gs j hidden O cut i randomRows r := by
  unfold oracleHybridTable
  split
  · rfl
  · apply realOracleRow_update_of_row_ne
    exact Or.inr (hne.imp (fun hi h => hi (Fin.ext h)) id)

/-- The locally computed label in a real row before either of its two pads. -/
def oracleRowPlain {n : ℕ} (K : ℕ → WireKeys n) (base i : ℕ)
    (g : FixedTopology.Gate) (r : Row) : Label (n+1) :=
  wireLabel (K (base+i)) (g.table (xor r.1 (K g.left).flip) (xor r.2 (K g.right).flip))

/-- Evaluate the chosen port of a real row using the given oracle. -/
def oracleRowPadAt {n : ℕ} (F : PRFFunction n) (nonce : Str)
    (K : ℕ → WireKeys n) (j : ℕ) (hidden : Bool) (O : Str → Label (n+1))
    (i : ℕ) (g : FixedTopology.Gate) (r : Row) (port : Bool) : Label (n+1) :=
  if port then
    addressedPad F K j hidden O g.right (xor r.2 (K g.right).flip) (padAddress nonce i r true)
  else
    addressedPad F K j hidden O g.left (xor r.1 (K g.left).flip) (padAddress nonce i r false)

theorem oracleRowPadAt_update_other_port {n : ℕ} (F : PRFFunction n) (nonce : Str)
    (K : ℕ → WireKeys n) (j : ℕ) (hidden : Bool) (O : Str → Label (n+1))
    (i : ℕ) (g : FixedTopology.Gate) (r : Row) (port : Bool) (v : Label (n+1)) :
    oracleRowPadAt F nonce K j hidden (Function.update O (padAddress nonce i r port) v) i g r
      (!port) = oracleRowPadAt F nonce K j hidden O i g r (!port) := by
  have sep : padAddress nonce i r (!port) ≠ padAddress nonce i r port := by
    intro h
    have hp := (padAddress_inj h).2.2.2
    cases port <;> contradiction
  cases port
  · exact addressedPad_update_of_ne _ _ _ _ _ _ _ _ _ _ sep
  · exact addressedPad_update_of_ne _ _ _ _ _ _ _ _ _ _ sep

/-- Updating a row at its designated hidden port changes precisely that pad. The
opposite pad may use the same hidden key because its port address still differs. -/
theorem realOracleRow_update_marked {n : ℕ} (F : PRFFunction n) (nonce : Str)
    (K : ℕ → WireKeys n) (j : ℕ) (hidden : Bool) (O : Str → Label (n+1))
    (base : ℕ) (gs : List FixedTopology.Gate) (i : Fin gs.length)
    (r : Row) (port : Bool) (v : Label (n+1))
    (h : portKeyAt K gs i r port = (j,hidden)) :
    realOracleRow F nonce K j hidden (Function.update O (padAddress nonce i.val r port) v)
      base i.val gs[i] r =
    xorLabel (oracleRowPlain K base i.val gs[i] r)
      (xorLabel v (oracleRowPadAt F nonce K j hidden O i.val gs[i] r (!port))) := by
  let O' := Function.update O (padAddress nonce i.val r port) v
  have hOther := oracleRowPadAt_update_other_port F nonce K j hidden O i.val gs[i] r port v
  change oracleRowPadAt F nonce K j hidden O' i.val gs[i] r (!port) = _ at hOther
  have hMarked : oracleRowPadAt F nonce K j hidden O' i.val gs[i] r port = v := by
    cases port
    · have hk : gs[i].left = j ∧ xor r.1 (K gs[i].left).flip = hidden := by
        simpa [portKeyAt] using h
      change addressedPad F K j hidden O' gs[i].left (xor r.1 (K gs[i].left).flip)
        (padAddress nonce i.val r false) = v
      unfold addressedPad
      rw [if_pos hk]
      exact Function.update_self _ _ _
    · have hk : gs[i].right = j ∧ xor r.2 (K gs[i].right).flip = hidden := by
        simpa [portKeyAt] using h
      change addressedPad F K j hidden O' gs[i].right (xor r.2 (K gs[i].right).flip)
        (padAddress nonce i.val r true) = v
      unfold addressedPad
      rw [if_pos hk]
      exact Function.update_self _ _ _
  change xorLabel (oracleRowPlain K base i.val gs[i] r)
    (xorLabel (oracleRowPadAt F nonce K j hidden O' i.val gs[i] r false)
      (oracleRowPadAt F nonce K j hidden O' i.val gs[i] r true)) = _
  cases port
  · exact congrArg (fun p => xorLabel (oracleRowPlain K base i.val gs[i] r) p)
      (congrArg₂ xorLabel hMarked hOther)
  · rw [show oracleRowPadAt F nonce K j hidden O' i.val gs[i] r true = v from hMarked]
    change oracleRowPadAt F nonce K j hidden O' i.val gs[i] r false = _ at hOther
    rw [hOther]
    congr 1
    funext k
    exact Bool.xor_comm _ _

theorem oracleHybridTable_update_marked {n : ℕ} (F : PRFFunction n) (nonce : Str)
    (K : ℕ → WireKeys n) (start : Str) (gs : List FixedTopology.Gate) (j : ℕ)
    (hidden : Bool) (O : Str → Label (n+1)) (cut : ℕ) (i : Fin gs.length)
    (randomRows : Table (n+1)) (r : Row) (port : Bool) (v : Label (n+1))
    (hKey : portKeyAt K gs i r port = (j,hidden))
    (hRow : ¬ (cellNumber i.val r < cut ∧ r ≠ activeRowAt K start gs i)) :
    oracleHybridTable F nonce K start gs j hidden
      (Function.update O (padAddress nonce i.val r port) v) cut i randomRows r =
    xorLabel (oracleRowPlain K start.length i.val gs[i] r)
      (xorLabel v (oracleRowPadAt F nonce K j hidden O i.val gs[i] r (!port))) := by
  unfold oracleHybridTable
  rw [if_neg hRow]
  exact realOracleRow_update_marked F nonce K j hidden O start.length gs i r port v hKey

/-- Override exactly the designated row in the emitted challenge word. -/
def oracleChallengeWithRow {n : ℕ} (F : PRFFunction n) (nonce : Str)
    (K : ℕ → WireKeys n) (start : Str) (gs : List FixedTopology.Gate)
    (outs : List ℕ) (j : ℕ) (hidden : Bool) (O : Str → Label (n+1))
    (cut : ℕ) (R : Fin gs.length → Table (n+1)) (i : Fin gs.length) (r : Row) (v : Label (n+1)) : Str :=
  nonce ++ (List.ofFn (fun q => tableWord (fun t =>
    if q=i ∧ t=r then v else oracleHybridTable F nonce K start gs j hidden O cut q (R q) t))).flatten ++
    realOutputMasks K outs

/-- Using the protected pad affects exactly the designated row. All remaining
rows keep their values even if they use other pads from the same key. -/
theorem oracleChallengeWord_markedPad {n : ℕ} (F : PRFFunction n) (nonce : Str)
    (K : ℕ → WireKeys n) (start : Str) (gs : List FixedTopology.Gate)
    (outs : List ℕ) (j : ℕ) (hidden : Bool) (O : Str → Label (n+1))
    (i : Fin gs.length) (r : Row) (port : Bool) (v : Label (n+1))
    (R : Fin gs.length → Table (n+1)) (hPort : portKeyAt K gs i r port = (j,hidden)) :
    oracleChallengeWord F nonce K start gs outs j hidden
      (Function.update O (padAddress nonce i.val r port) v) (cellNumber i.val r) R =
    oracleChallengeWithRow F nonce K start gs outs j hidden O (cellNumber i.val r) R i r
      (xorLabel (oracleRowPlain K start.length i.val gs[i] r)
        (xorLabel v (oracleRowPadAt F nonce K j hidden O i.val gs[i] r (!port)))) := by
  unfold oracleChallengeWord oracleChallengeWithRow
  apply congrArg (fun words : List Str => nonce ++ words.flatten ++ realOutputMasks K outs)
  apply congrArg List.ofFn
  funext q
  apply congrArg tableWord
  funext t
  by_cases h : q=i ∧ t=r
  · obtain ⟨rfl,rfl⟩ := h
    simp only [and_self,if_true]
    exact oracleHybridTable_update_marked F nonce K start gs j hidden O (cellNumber q.val t)
      q (R q) t port v hPort (fun hc => (Nat.lt_irrefl _) hc.1)
  · rw [if_neg h]
    exact oracleHybridTable_update_of_row_ne F nonce K start gs j hidden O
      (cellNumber i.val r) q i (R q) t r port v (not_and_or.mp h)

/-- Advancing a cut by one changes only its marked inactive row, and uses the
corresponding entry of the independent row table there. -/
theorem oracleChallengeWord_nextCut {n : ℕ} (F : PRFFunction n) (nonce : Str)
    (K : ℕ → WireKeys n) (start : Str) (gs : List FixedTopology.Gate)
    (outs : List ℕ) (j : ℕ) (hidden : Bool) (O : Str → Label (n+1))
    (i : Fin gs.length) (r : Row) (R : Fin gs.length → Table (n+1))
    (hInactive : r ≠ activeRowAt K start gs i) :
    oracleChallengeWord F nonce K start gs outs j hidden O (cellNumber i.val r+1) R =
      oracleChallengeWithRow F nonce K start gs outs j hidden O (cellNumber i.val r) R i r (R i r) := by
  unfold oracleChallengeWord oracleChallengeWithRow
  apply congrArg (fun words : List Str => nonce ++ words.flatten ++ realOutputMasks K outs)
  apply congrArg List.ofFn
  funext q
  apply congrArg tableWord
  funext t
  by_cases h : q=i ∧ t=r
  · obtain ⟨rfl,rfl⟩ := h
    simp [oracleHybridTable,hInactive]
  · have he : cellNumber q.val t ≠ cellNumber i.val r := by
      intro he
      exact h ⟨Fin.ext (cellNumber_inj he).1,(cellNumber_inj he).2⟩
    have hLt : cellNumber q.val t < cellNumber i.val r+1 ↔ cellNumber q.val t < cellNumber i.val r := by
      omega
    simp only [if_neg h,oracleHybridTable,hLt]

private theorem oracleChallengeWithRow_ignoresMarkedTape {n : ℕ} (F : PRFFunction n) (nonce : Str)
    (K : ℕ → WireKeys n) (start : Str) (gs : List FixedTopology.Gate) (outs : List ℕ)
    (j : ℕ) (hidden : Bool) (O : Str → Label (n+1)) (cut : ℕ)
    (R : Fin gs.length → Table (n+1)) (i : Fin gs.length) (r : Row) (v : Label (n+1)) :
    oracleChallengeWithRow F nonce K start gs outs j hidden O cut
      (fun q t => if q=i ∧ t=r then v else R q t) i r v =
    oracleChallengeWithRow F nonce K start gs outs j hidden O cut R i r v := by
  unfold oracleChallengeWithRow
  apply congrArg (fun rows : List Str => nonce ++ rows.flatten ++ realOutputMasks K outs)
  apply congrArg List.ofFn
  funext q
  apply congrArg tableWord
  funext t
  by_cases h : q=i ∧ t=r
  · simp only [if_pos h]
  · simp only [oracleHybridTable,if_neg h]

end PPSLattice.GarbRows


theorem solution {β : Type} {n : ℕ}
    (F : PRFFunction n) (nonce : Str) (K : ℕ → WireKeys n) (start : Str)
    (gs : List FixedTopology.Gate) (outs : List ℕ) (j : ℕ) (hidden : Bool)
    (O : Str → Label (n+1)) (R : Fin gs.length → Table (n+1))
    (i : Fin gs.length) (r : Row) (port : Bool)
    (hHit : portKeyAt K gs i r port = (j,hidden)) (hInactive : r ≠ activeRowAt K start gs i)
    (observe : Str → PMF β) :
    ((PMF.uniformOfFintype (Label (n+1))).bind fun v =>
      observe (oracleChallengeWord F nonce K start gs outs j hidden
        (Function.update O (padAddress nonce i.val r port) v) (cellNumber i.val r) R)) =
    ((PMF.uniformOfFintype (Label (n+1))).bind fun v =>
      observe (oracleChallengeWord F nonce K start gs outs j hidden O (cellNumber i.val r+1)
        (fun q t => if q=i ∧ t=r then v else R q t))) := by
  let U := PMF.uniformOfFintype (Label (n+1))
  let fill (v : Label (n+1)) := observe (oracleChallengeWithRow F nonce K start gs outs j hidden O
    (cellNumber i.val r) R i r v)
  let xorPad (v : Label (n+1)) := xorLabel (oracleRowPlain K start.length i.val gs[i] r)
    (xorLabel v (oracleRowPadAt F nonce K j hidden O i.val gs[i] r (!port)))
  have hLeft : (fun v => observe (oracleChallengeWord F nonce K start gs outs j hidden
      (Function.update O (padAddress nonce i.val r port) v) (cellNumber i.val r) R)) = fill ∘ xorPad := by
    funext v
    exact congrArg observe (oracleChallengeWord_markedPad F nonce K start gs outs j hidden O i r port v R hHit)
  have hRight : (fun v => observe (oracleChallengeWord F nonce K start gs outs j hidden O
      (cellNumber i.val r+1) (fun q t => if q=i ∧ t=r then v else R q t))) = fill := by
    funext v
    rw [oracleChallengeWord_nextCut _ _ _ _ _ _ _ _ _ _ _ _ hInactive]
    simp only [and_self,if_true]
    exact congrArg observe (oracleChallengeWithRow_ignoresMarkedTape F nonce K start gs outs j hidden O
      (cellNumber i.val r) R i r v)
  rw [hLeft,hRight,← PMF.bind_map]
  change (U.map xorPad).bind fill = U.bind fill
  rw [show U.map xorPad = U from uniform_replacement_cell _ _]
