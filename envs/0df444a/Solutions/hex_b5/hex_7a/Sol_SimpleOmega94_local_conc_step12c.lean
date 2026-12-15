-- Prove2me | solution 1 for SimpleOmega94.local_conc_step12c
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-15T04:03:33.311784+00:00
-- url     : https://prove2.me/submissions/3bf871a6-540e-48a9-a0b7-7c5ce845c1c7

import Definitions.hex_0c.hex_9c.Def_SimpleOmega94_CauchyPairing
import Theorems.hex_15.hex_a6.Thm_SimpleOmega94_local_conc_step10
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic

set_option autoImplicit false

open BigOperators SimpleOmega94
open scoped Classical

noncomputable section

private lemma strictPart_zero_eq_empty (I : StrictPart 0) : I.1 = ∅ := by
  by_contra hne
  obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  have h1 : 2 * m + 1 ≤ ∑ i ∈ I.1, (2 * i + 1) :=
    Finset.single_le_sum (f := fun i => 2 * i + 1) (fun _ _ => Nat.zero_le _) hm
  have h2 := I.2
  omega


private lemma part12d_step6_split {K : Type} [Field K]
    {D g R numHost numCols nExt numVerts : ℕ}
    (adj : Fin numHost → Fin numHost → Bool)
    (col : Fin numHost → Fin numCols)
    (deg' extDeg : Fin numVerts → ℕ)
    (hostOf : Fin numVerts → Fin numHost)
    (locIdx : Fin numVerts → Fin (100 * D))
    (isAnchor : Fin numVerts → Bool)
    (inBundleW : Fin numVerts → Fin numVerts → ℕ)
    (vExtBit : ∀ v : Fin numVerts, Fin (extDeg v) → Fin nExt)
    (tables' : ∀ v : Fin numVerts, (Fin (deg' v) → Bool) → K)
    (x : Fin nExt → Bool)
    (encOfQ : ∀ q : ℕ, (Fin q → Bool) ↪ StrictPart (8 * q ^ 2))
    (locQ : Fin numCols → (Fin numCols → Bool) →
      (Fin (100 * D) → Bool) → (Fin (100 * D) → Bool) →
      (Fin (100 * D) → Fin numCols → Fin (100 * D) → ℕ) → Fin (1 + 100 * D + g) → ℕ)
    (locForm :
      ∀ (myCol : Fin numCols) (nbrPres : Fin numCols → Bool)
        (vPres vAnc : Fin (100 * D) → Bool)
        (Q_loc : Fin (100 * D) → Fin numCols → Fin (100 * D) → ℕ),
        (∀ s : Fin (1 + 100 * D + g),
          StrictPart (8 * (locQ myCol nbrPres vPres vAnc Q_loc s) ^ 2)) → K)
    (locVertBulk :
      ∀ (myDeg myExtDeg : ℕ) (myBW : Fin numCols → Fin (100 * D) → ℕ),
        ((Fin myDeg → Bool) → K) → (Fin myExtDeg → Bool) →
        (Fin (∑ c' : Fin numCols, ∑ j : Fin (100 * D), myBW c' j % R) → Bool) →
        (Fin R → StrictPart (8 * (∑ c' : Fin numCols, ∑ j : Fin (100 * D), myBW c' j / R) ^ 2)) → K)
    (gOcc : Fin numCols → (Fin numCols → Bool) → (Fin numCols → Bool) → K) :
    let nbrOf (h : Fin numHost) (c' : Fin numCols) : Option (Fin numHost) :=
      @dite _ (∃ h' : Fin numHost, (h' = h ∨ adj h h' = true) ∧ col h' = c')
        (Classical.propDecidable _)
        (fun hex => some (Classical.choose hex)) (fun _ => none)
    let vertAt (h : Fin numHost) (i : Fin (100 * D)) : Option (Fin numVerts) :=
      @dite _ (∃ v : Fin numVerts, hostOf v = h ∧ locIdx v = i)
        (Classical.propDecidable _)
        (fun hex => some (Classical.choose hex)) (fun _ => none)
    let nbrPres (h : Fin numHost) (c' : Fin numCols) : Bool := (nbrOf h c').isSome
    let vPres (h : Fin numHost) (i : Fin (100 * D)) : Bool := (vertAt h i).isSome
    let vAnc (h : Fin numHost) (i : Fin (100 * D)) : Bool :=
      match vertAt h i with | none => false | some v => isAnchor v
    let occ (h : Fin numHost) : Bool := decide (∃ i : Fin (100 * D), vPres h i = true)
    let nbrOcc (h : Fin numHost) (c' : Fin numCols) : Bool :=
      match nbrOf h c' with | none => false | some h' => occ h'
    let inBundleW' (u v : Fin numVerts) : ℕ := ((inBundleW u v + R - 1) / R) * R
    let bwLoc (v : Fin numVerts) (c' : Fin numCols) (j : Fin (100 * D)) : ℕ :=
      match nbrOf (hostOf v) c' with
      | none => 0
      | some h' => match vertAt h' j with
        | none => 0
        | some u => inBundleW v u
    let bwLoc' (v : Fin numVerts) (c' : Fin numCols) (j : Fin (100 * D)) : ℕ :=
      ((bwLoc v c' j + R - 1) / R) * R
    let Q_loc (h : Fin numHost) (i : Fin (100 * D)) (c' : Fin numCols)
        (j : Fin (100 * D)) : ℕ :=
      match vertAt h i with
      | none => 0
      | some v => bwLoc' v c' j / R
    let qV' (v : Fin numVerts) : ℕ := ∑ u : Fin numVerts, inBundleW' v u / R
    let SeamIdx := { e : Fin numHost × Fin numHost // e.1.1 < e.2.1 ∧ adj e.1 e.2 = true }
    let qSeam' (e : SeamIdx) : ℕ :=
      ∑ v ∈ Finset.univ.filter (fun v => hostOf v = e.1.1),
        ∑ u ∈ Finset.univ.filter (fun u => hostOf u = e.1.2),
          inBundleW' v u / R
    let Occ := Finset.univ.filter (fun h : Fin numHost => occ h = true)
    let RemIdx := Σ p : { p : Fin numVerts × Fin numVerts // p.1.1 < p.2.1 },
      Fin (inBundleW' p.1.1 p.1.2 % R)
    ∀ (vRemEdge : ∀ v : Fin numVerts, Fin (∑ c', ∑ j,
        (match nbrOf (hostOf v) c' with
         | some h' => match vertAt h' j with | some u => inBundleW' v u | none => 0
         | none => 0) % R) → RemIdx)
      (hRemEmpty : IsEmpty RemIdx)
      (cellTuple :
        (∀ e : SeamIdx, Fin R → StrictPart (8 * (qSeam' e) ^ 2)) →
        (∀ v : Fin numVerts, Fin R → StrictPart (8 * (∑ c', ∑ j,
          (match nbrOf (hostOf v) c' with
           | some h' => match vertAt h' j with | some u => inBundleW' v u | none => 0
           | none => 0) / R) ^ 2)) →
        ∀ (h : Fin numHost) (_sp : Fin R) (s : Fin (1 + 100 * D + g)),
          StrictPart (8 * (locQ (col h) (nbrPres h) (vPres h) (vAnc h)
            (fun i c' j => match vertAt h i with
              | some v => (match nbrOf (hostOf v) c' with
                  | some h' => match vertAt h' j with | some u => inBundleW' v u | none => 0
                  | none => 0) / R
              | none => 0) s) ^ 2))
      (hbwLoc'_eq : ∀ v c' j,
        (match nbrOf (hostOf v) c' with
         | some h' => match vertAt h' j with | some u => inBundleW' v u | none => 0
         | none => 0) = bwLoc' v c' j)
      (hqV_eq : ∀ v, qV' v = ∑ c' : Fin numCols, ∑ j : Fin (100 * D), bwLoc' v c' j / R)
      (hQloc_eq : ∀ h,
        (fun i c' j => match vertAt h i with
          | some v => (match nbrOf (hostOf v) c' with
              | some h' => match vertAt h' j with | some u => inBundleW' v u | none => 0
              | none => 0) / R
          | none => 0) = Q_loc h)
      (hUnocc_locQ0 : ∀ h s,
        locQ (col h) (nbrPres h) (fun _ => false) (fun _ => false) (fun _ _ _ => 0) s = 0)
      (_hUnocc_data : ∀ h, occ h = false →
        vPres h = (fun _ => false) ∧ vAnc h = (fun _ => false) ∧ Q_loc h = (fun _ _ _ => 0))
      (_hStep10a_eq :
        (∏ h ∈ Finset.univ.filter (fun h : Fin numHost => occ h = false),
          (locForm (col h) (nbrPres h) (fun _ => false) (fun _ => false) (fun _ _ _ => 0)
            (fun s => ⟨(encOfQ 0 Fin.elim0).1, by
              rw [hUnocc_locQ0 h s]; exact (encOfQ 0 Fin.elim0).2⟩)) ^ R) =
        ∏ h ∈ Occ, (gOcc (col h) (nbrPres h) (nbrOcc h)) ^ R),
      (∑ I_seam : ∀ e : SeamIdx, Fin R → StrictPart (8 * (qSeam' e) ^ 2),
        ∑ I_vert : ∀ v : Fin numVerts, Fin R → StrictPart (8 * (∑ c', ∑ j,
            (match nbrOf (hostOf v) c' with
             | some h' => match vertAt h' j with | some u => inBundleW' v u | none => 0
             | none => 0) / R) ^ 2),
          (∏ v : Fin numVerts,
            locVertBulk (deg' v) (extDeg v)
              (fun c' j => match nbrOf (hostOf v) c' with
                | some h' => match vertAt h' j with | some u => inBundleW' v u | none => 0
                | none => 0)
              (tables' v) (fun p => x (vExtBit v p))
              (fun q => IsEmpty.elim hRemEmpty (vRemEdge v q)) (I_vert v)) *
          (∏ h : Fin numHost, ∏ sp : Fin R,
            locForm (col h) (nbrPres h) (vPres h) (vAnc h)
              (fun i c' j => match vertAt h i with
                | some v => (match nbrOf (hostOf v) c' with
                    | some h' => match vertAt h' j with | some u => inBundleW' v u | none => 0
                    | none => 0) / R
                | none => 0)
              (cellTuple I_seam I_vert h sp))) =
      (∏ h ∈ Occ, (gOcc (col h) (nbrPres h) (nbrOcc h)) ^ R) *
      ∑ I_vert : ∀ v : Fin numVerts, Fin R → StrictPart (8 * (qV' v) ^ 2),
        (∏ v : Fin numVerts,
          locVertBulk (deg' v) (extDeg v) (bwLoc' v) (tables' v)
            (fun p => x (vExtBit v p))
            (fun q => Fin.elim0 ⟨q.1, by
              have h0 : ∑ c' : Fin numCols, ∑ j : Fin (100 * D), bwLoc' v c' j % R = 0 := by
                refine Finset.sum_eq_zero fun c' _ => Finset.sum_eq_zero fun j _ => ?_
                dsimp only [bwLoc']; exact Nat.mul_mod_left _ _
              omega⟩)
            (fun sp => ⟨(I_vert v sp).1, by rw [← hqV_eq v]; exact (I_vert v sp).2⟩)) *
        (∑ I_seam : ∀ e : SeamIdx, Fin R → StrictPart (8 * (qSeam' e) ^ 2),
          ∏ h ∈ Occ, ∏ sp : Fin R,
            locForm (col h) (nbrPres h) (vPres h) (vAnc h) (Q_loc h)
              (fun s => ⟨(cellTuple I_seam
                (fun v sp => ⟨(I_vert v sp).1, by
                  have h1 : (∑ c', ∑ j, (match nbrOf (hostOf v) c' with
                    | some h' => match vertAt h' j with | some u => inBundleW' v u | none => 0
                    | none => 0) / R) = qV' v := by
                    rw [hqV_eq v]; refine Finset.sum_congr rfl fun c' _ =>
                      Finset.sum_congr rfl fun j _ => by rw [hbwLoc'_eq v c' j]
                  rw [h1]; exact (I_vert v sp).2⟩) h sp s).1, by
                rw [← hQloc_eq h]; exact (cellTuple I_seam _ h sp s).2⟩)) := by
  intro nbrOf vertAt nbrPres vPres vAnc occ nbrOcc inBundleW' bwLoc bwLoc' Q_loc qV' SeamIdx
    qSeam' Occ RemIdx vRemEdge hRemEmpty cellTuple hbwLoc'_eq hqV_eq hQloc_eq
    hUnocc_locQ0 hUnocc_data hStep10a_eq
  have hbw_fun : ∀ v : Fin numVerts,
      (fun c' j => match nbrOf (hostOf v) c' with
        | some h' => match vertAt h' j with | some u => inBundleW' v u | none => 0
        | none => 0) = bwLoc' v := fun v => funext fun c' => funext fun j => hbwLoc'_eq v c' j
  have hqV_fun : ∀ v : Fin numVerts,
      (∑ c', ∑ j, (match nbrOf (hostOf v) c' with
        | some h' => match vertAt h' j with | some u => inBundleW' v u | none => 0
        | none => 0) / R) = qV' v := fun v => by
    rw [hqV_eq v]
    refine Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hbwLoc'_eq v c' j]
  let eIVert : (∀ v : Fin numVerts, Fin R → StrictPart (8 * (∑ c', ∑ j,
        (match nbrOf (hostOf v) c' with
         | some h' => match vertAt h' j with | some u => inBundleW' v u | none => 0
         | none => 0) / R) ^ 2)) ≃
      (∀ v : Fin numVerts, Fin R → StrictPart (8 * (qV' v) ^ 2)) :=
    { toFun := fun IV v sp => ⟨(IV v sp).1, by rw [← hqV_fun v]; exact (IV v sp).2⟩
      invFun := fun IV v sp => ⟨(IV v sp).1, by rw [hqV_fun v]; exact (IV v sp).2⟩
      left_inv := fun _ => funext fun _ => funext fun _ => Subtype.ext rfl
      right_inv := fun _ => funext fun _ => funext fun _ => Subtype.ext rfl }
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Fintype.sum_equiv eIVert _ _ fun I_vert0 => ?_
  rw [← Finset.mul_sum, ← mul_assoc, mul_comm (∏ h ∈ Occ, _), mul_assoc]
  have hbulk_eq :
      (∏ v : Fin numVerts,
        locVertBulk (deg' v) (extDeg v)
          (fun c' j => match nbrOf (hostOf v) c' with
            | some h' => match vertAt h' j with | some u => inBundleW' v u | none => 0
            | none => 0)
          (tables' v) (fun p => x (vExtBit v p))
          (fun q => IsEmpty.elim hRemEmpty (vRemEdge v q)) (I_vert0 v)) =
      ∏ v : Fin numVerts,
        locVertBulk (deg' v) (extDeg v) (bwLoc' v) (tables' v)
          (fun p => x (vExtBit v p))
          (fun q => Fin.elim0 ⟨q.1, by
            have h0 : ∑ c' : Fin numCols, ∑ j : Fin (100 * D), bwLoc' v c' j % R = 0 := by
              refine Finset.sum_eq_zero fun c' _ => Finset.sum_eq_zero fun j _ => ?_
              dsimp only [bwLoc']; exact Nat.mul_mod_left _ _
            omega⟩)
          (fun sp => ⟨(eIVert I_vert0 v sp).1, by rw [← hqV_eq v]; exact (eIVert I_vert0 v sp).2⟩) := by
    refine Finset.prod_congr rfl fun v _ => ?_
    have hbwv := hbw_fun v
    have hgen : ∀ (bw1 bw2 : Fin numCols → Fin (100 * D) → ℕ) (hbw : bw1 = bw2)
        (f1 : Fin (∑ c', ∑ j, bw1 c' j % R) → Bool)
        (f2 : Fin (∑ c', ∑ j, bw2 c' j % R) → Bool)
        (hrem : ∑ c', ∑ j, bw2 c' j % R = 0)
        (iv1 : Fin R → StrictPart (8 * (∑ c', ∑ j, bw1 c' j / R) ^ 2))
        (iv2 : Fin R → StrictPart (8 * (∑ c', ∑ j, bw2 c' j / R) ^ 2))
        (hiv : ∀ sp, (iv1 sp).1 = (iv2 sp).1),
        locVertBulk (deg' v) (extDeg v) bw1 (tables' v) (fun p => x (vExtBit v p)) f1 iv1 =
        locVertBulk (deg' v) (extDeg v) bw2 (tables' v) (fun p => x (vExtBit v p)) f2 iv2 := by
      intro bw1 bw2 hbw f1 f2 hrem iv1 iv2 hiv
      subst hbw
      have hf : f1 = f2 := funext fun q => absurd q.2 (by omega)
      have hi : iv1 = iv2 := funext fun sp => Subtype.ext (hiv sp)
      rw [hf, hi]
    refine hgen _ _ hbwv _ _ ?_ _ _ fun _ => rfl
    refine Finset.sum_eq_zero fun c' _ => Finset.sum_eq_zero fun j _ => ?_
    dsimp only [bwLoc']; exact Nat.mul_mod_left _ _
  rw [hbulk_eq]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun I_seam _ => ?_
  have hpart_prod :
      (∏ h : Fin numHost, ∏ sp : Fin R,
        locForm (col h) (nbrPres h) (vPres h) (vAnc h)
          (fun i c' j => match vertAt h i with
            | some v => (match nbrOf (hostOf v) c' with
                | some h' => match vertAt h' j with | some u => inBundleW' v u | none => 0
                | none => 0) / R
            | none => 0)
          (cellTuple I_seam I_vert0 h sp)) =
      (∏ h ∈ Finset.univ.filter (fun h : Fin numHost => occ h = false),
        ∏ sp : Fin R,
          locForm (col h) (nbrPres h) (vPres h) (vAnc h) (Q_loc h)
            (fun s => ⟨(cellTuple I_seam I_vert0 h sp s).1, by
              rw [← hQloc_eq h]; exact (cellTuple I_seam I_vert0 h sp s).2⟩)) *
      (∏ h ∈ Occ,
        ∏ sp : Fin R,
          locForm (col h) (nbrPres h) (vPres h) (vAnc h) (Q_loc h)
            (fun s => ⟨(cellTuple I_seam I_vert0 h sp s).1, by
              rw [← hQloc_eq h]; exact (cellTuple I_seam I_vert0 h sp s).2⟩)) := by
    have hdisj : Disjoint (Finset.univ.filter fun h : Fin numHost => occ h = false) Occ := by
      rw [Finset.disjoint_filter]; intro h _ h1 h2; rw [h1] at h2; exact Bool.false_ne_true h2
    have hunion : (Finset.univ.filter fun h : Fin numHost => occ h = false) ∪ Occ = Finset.univ := by
      ext h; simp only [Occ, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases occ h <;> simp
    conv_lhs => rw [← hunion, Finset.prod_union hdisj]
    congr 1 <;> refine Finset.prod_congr rfl fun h _ => Finset.prod_congr rfl fun sp _ => ?_
    all_goals
      have hq := hQloc_eq h
      have hgen : ∀ (q1 q2 : Fin (100 * D) → Fin numCols → Fin (100 * D) → ℕ) (hq : q1 = q2)
          (t1 : ∀ s : Fin (1 + 100 * D + g), StrictPart (8 * (locQ (col h) (nbrPres h) (vPres h) (vAnc h) q1 s) ^ 2))
          (t2 : ∀ s : Fin (1 + 100 * D + g), StrictPart (8 * (locQ (col h) (nbrPres h) (vPres h) (vAnc h) q2 s) ^ 2))
          (ht : ∀ s, (t1 s).1 = (t2 s).1),
          locForm (col h) (nbrPres h) (vPres h) (vAnc h) q1 t1 =
          locForm (col h) (nbrPres h) (vPres h) (vAnc h) q2 t2 := by
        intro q1 q2 hq t1 t2 ht; subst hq
        have : t1 = t2 := funext fun s => Subtype.ext (ht s)
        rw [this]
      exact hgen _ _ hq _ _ fun _ => rfl
  rw [hpart_prod]
  have hUnocc_eq :
      (∏ h ∈ Finset.univ.filter (fun h : Fin numHost => occ h = false),
        ∏ sp : Fin R,
          locForm (col h) (nbrPres h) (vPres h) (vAnc h) (Q_loc h)
            (fun s => ⟨(cellTuple I_seam I_vert0 h sp s).1, by
              rw [← hQloc_eq h]; exact (cellTuple I_seam I_vert0 h sp s).2⟩)) =
      ∏ h ∈ Occ, (gOcc (col h) (nbrPres h) (nbrOcc h)) ^ R := by
    rw [← hStep10a_eq]
    refine Finset.prod_congr rfl fun h hh => ?_
    have hfalse : occ h = false := (Finset.mem_filter.mp hh).2
    obtain ⟨hvP, hvA, hQl⟩ := hUnocc_data h hfalse
    have hct_eq : ∀ sp : Fin R,
        locForm (col h) (nbrPres h) (vPres h) (vAnc h) (Q_loc h)
          (fun s => ⟨(cellTuple I_seam I_vert0 h sp s).1, by
            rw [← hQloc_eq h]; exact (cellTuple I_seam I_vert0 h sp s).2⟩) =
        locForm (col h) (nbrPres h) (fun _ => false) (fun _ => false) (fun _ _ _ => 0)
          (fun s => ⟨(encOfQ 0 Fin.elim0).1, by
            rw [hUnocc_locQ0 h s]; exact (encOfQ 0 Fin.elim0).2⟩) := by
      intro sp
      have hgen : ∀ (vp1 vp2 va1 va2 : Fin (100 * D) → Bool)
          (ql1 ql2 : Fin (100 * D) → Fin numCols → Fin (100 * D) → ℕ)
          (h1 : vp1 = vp2) (h2 : va1 = va2) (h3 : ql1 = ql2)
          (t1 : ∀ s : Fin (1 + 100 * D + g), StrictPart (8 * (locQ (col h) (nbrPres h) vp1 va1 ql1 s) ^ 2))
          (t2 : ∀ s : Fin (1 + 100 * D + g), StrictPart (8 * (locQ (col h) (nbrPres h) vp2 va2 ql2 s) ^ 2))
          (ht : ∀ s, (t1 s).1 = (t2 s).1),
          locForm (col h) (nbrPres h) vp1 va1 ql1 t1 =
          locForm (col h) (nbrPres h) vp2 va2 ql2 t2 := by
        intro vp1 vp2 va1 va2 ql1 ql2 h1 h2 h3 t1 t2 ht
        subst h1; subst h2; subst h3
        have : t1 = t2 := funext fun s => Subtype.ext (ht s)
        rw [this]
      refine hgen _ _ _ _ _ _ hvP hvA hQl _ _ fun s => ?_
      have h0 : locQ (col h) (nbrPres h) (vPres h) (vAnc h) (Q_loc h) s = 0 := by
        rw [hvP, hvA, hQl]; exact hUnocc_locQ0 h s
      have hsum1 : ∑ i ∈ (cellTuple I_seam I_vert0 h sp s).1, (2 * i + 1) = 0 := by
        have hq : locQ (col h) (nbrPres h) (vPres h) (vAnc h)
            (fun i c' j => match vertAt h i with
              | some v => (match nbrOf (hostOf v) c' with
                  | some h' => match vertAt h' j with | some u => inBundleW' v u | none => 0
                  | none => 0) / R
              | none => 0) s = 0 := by
          calc _ = locQ (col h) (nbrPres h) (vPres h) (vAnc h) (Q_loc h) s :=
                congrFun (congrArg (locQ (col h) (nbrPres h) (vPres h) (vAnc h)) (hQloc_eq h)) s
            _ = 0 := h0
        calc ∑ i ∈ (cellTuple I_seam I_vert0 h sp s).1, (2 * i + 1)
            = 8 * locQ (col h) (nbrPres h) (vPres h) (vAnc h) _ s ^ 2 :=
              (cellTuple I_seam I_vert0 h sp s).2
          _ = 8 * 0 ^ 2 := by rw [hq]
          _ = 0 := by simp
      have hsum2 : ∑ i ∈ (encOfQ 0 Fin.elim0).1, (2 * i + 1) = 0 := by
        simpa using (encOfQ 0 Fin.elim0).2
      rw [strictPart_zero_eq_empty ⟨_, hsum1⟩, strictPart_zero_eq_empty ⟨_, hsum2⟩]
    simp_rw [hct_eq]
    rw [Finset.prod_const, Finset.card_fin]
  rw [hUnocc_eq]
  congr 1


private lemma part12d_step10b_inner {K : Type} [Field K]
    {D g M_gen N_gen R numHost numVerts : ℕ}
    (hg : 1 ≤ g) (hMgen_pos : 1 ≤ M_gen) (hR : 1 ≤ R)
    (adj : Fin numHost → Fin numHost → Bool)
    (hAdjSym : ∀ u v, adj u v = adj v u)
    (hAdjIrr : ∀ u, adj u u = false)
    (hDegG : ∀ u, (Finset.univ.filter fun v => adj u v = true).card ≤ g)
    (hostOf : Fin numVerts → Fin numHost)
    (occ : Fin numHost → Bool)
    (qV' : Fin numVerts → ℕ)
    (qSeam' : { e : Fin numHost × Fin numHost // e.1.1 < e.2.1 ∧ adj e.1 e.2 = true } → ℕ)
    (seamAt : Fin numHost → Fin g → Option { e : Fin numHost × Fin numHost // e.1.1 < e.2.1 ∧ adj e.1 e.2 = true })
    (slotVert : Fin numHost → Fin (1 + 100 * D) → Option (Fin numVerts))
    (hSlotVert_host : ∀ h i v, slotVert h i = some v → hostOf v = h)
    (h_vert : Fin numHost → Fin (1 + 100 * D) → ℕ)
    (hh_vert_def : ∀ h i, h_vert h i = match slotVert h i with | some v => 8 * (qV' v) ^ 2 | none => 0)
    (h_seam : { e : Fin numHost × Fin numHost // e.1.1 < e.2.1 ∧ adj e.1 e.2 = true } → ℕ)
    (hh_seam_def : ∀ e, h_seam e = 8 * (qSeam' e) ^ 2)
    (h_cell : Fin numHost → Fin (1 + 100 * D + g) → ℕ)
    (hh_cell_def : ∀ h s, h_cell h s =
      if hs : s.1 < 1 + 100 * D then h_vert h ⟨s.1, hs⟩
      else match seamAt h ⟨s.1 - (1 + 100 * D), by omega⟩ with
        | none => 0
        | some e => h_seam e)
    (qCell : Fin numHost → Fin (1 + 100 * D + g) → ℕ)
    (hqCell_eq : ∀ h s, qCell h s = h_cell h s)
    (L_occ : ∀ h : Fin numHost, (∀ s : Fin (1 + 100 * D + g), StrictPart (qCell h s)) → K)
    (z_P : Fin (1 + 100 * D + g) → K)
    (ξ_P : Fin ((1 + 100 * D + g) * M_gen) → K)
    (hzP_inj : Function.Injective z_P) (hξP_inj : Function.Injective ξ_P)
    (hdisjP : ∀ i κ, z_P i ≠ ξ_P κ)
    (α_cell : Fin numHost → Finset (Fin ((1 + 100 * D + g) * M_gen)) → K)
    (α_zero : Finset (Fin ((1 + 100 * D + g) * M_gen)) → K)
    (I_vert : ∀ v : Fin numVerts, Fin R → StrictPart (8 * (qV' v) ^ 2))
    (ctFun :
      (∀ e : { e : Fin numHost × Fin numHost // e.1.1 < e.2.1 ∧ adj e.1 e.2 = true },
        Fin R → StrictPart (8 * (qSeam' e) ^ 2)) →
      ∀ (h : Fin numHost) (_sp : Fin R) (s : Fin (1 + 100 * D + g)),
        StrictPart (qCell h s))
    (hct_vert : ∀ I_seam h sp (i : Fin (1 + 100 * D)),
      (ctFun I_seam h sp ⟨i.1, by omega⟩).1 =
        match slotVert h i with | some v => (I_vert v sp).1 | none => ∅)
    (hct_seam : ∀ I_seam h sp (r : Fin g),
      (ctFun I_seam h sp ⟨1 + 100 * D + r.1, by omega⟩).1 =
        match seamAt h r with | some e => (I_seam e sp).1 | none => ∅)
    (hOcc_iff : ∀ h, occ h = true ↔ ∃ v : Fin numVerts, hostOf v = h)
    (hUnocc_seam : ∀ h, occ h = false → ∀ e, e.1.1 = h ∨ e.1.2 = h → qSeam' e = 0)
    (hSeamAt_inj : ∀ h r₁ r₂, seamAt h r₁ = seamAt h r₂ → seamAt h r₁ ≠ none → r₁ = r₂)
    (hSeamAt_inc : ∀ h r e, seamAt h r = some e → e.1.1 = h ∨ e.1.2 = h)
    (hSeamAt_surj : ∀ e, (∃ r : Fin g, seamAt e.1.1 r = some e) ∧ (∃ r : Fin g, seamAt e.1.2 r = some e))
    (hSeamSum_lt : ∀ h, (∑ r : Fin g, match seamAt h r with | none => 0 | some e => h_seam e) < 2 * M_gen)
    (hCellNmax : ∀ h,
      (∑ i : Fin (1 + 100 * D), Nat.sqrt (h_vert h i)) +
      Nat.sqrt (g * ∑ r : Fin g, match seamAt h r with | none => 0 | some e => h_seam e) ≤ N_gen)
    (hCellValid_all : ∀ h s, qCell h s % 2 = 0 ∧ qCell h s < 2 * M_gen)
    (hα_cell : ∀ h (I : Fin (1 + 100 * D + g) → Finset ℕ),
      (∀ s, ∀ m ∈ I s, m < M_gen) → (∑ s : Fin (1 + 100 * D + g), (I s).card) ≤ N_gen →
      (∑ T : Finset (Fin ((1 + 100 * D + g) * M_gen)), α_cell h T *
        pfaffianList (cauchyPairEntry (Fin.append z_P ξ_P))
          (((T.sort (· ≤ ·)).map fun κ => (Fin.natAdd (1 + 100 * D + g) κ, 0)) ++
            (List.finRange (1 + 100 * D + g)).flatMap fun s =>
              ((I s).sort (· ≤ ·)).map fun m => (Fin.castAdd ((1 + 100 * D + g) * M_gen) s, m))) =
      if hEq : ∀ s : Fin (1 + 100 * D + g), (∑ m ∈ I s, (2 * m + 1)) = qCell h s then
        L_occ h (fun s => ⟨I s, hEq s⟩)
      else 0)
    (hα0_eq : ∀ (I : Fin (1 + 100 * D + g) → Finset ℕ),
      (∀ s, ∀ m ∈ I s, m < M_gen) → (∑ s : Fin (1 + 100 * D + g), (I s).card) ≤ N_gen →
      (∑ T : Finset (Fin ((1 + 100 * D + g) * M_gen)), α_zero T *
        pfaffianList (cauchyPairEntry (Fin.append z_P ξ_P))
          (((T.sort (· ≤ ·)).map fun κ => (Fin.natAdd (1 + 100 * D + g) κ, 0)) ++
            (List.finRange (1 + 100 * D + g)).flatMap fun s =>
              ((I s).sort (· ≤ ·)).map fun m => (Fin.castAdd ((1 + 100 * D + g) * M_gen) s, m))) =
      if ∀ s : Fin (1 + 100 * D + g), (∑ m ∈ I s, (2 * m + 1)) = 0 then 1 else 0) :
    let s_cell : ℕ := 1 + 100 * D + g
    let ν : ℕ := s_cell * M_gen
    let SeamIdx := { e : Fin numHost × Fin numHost // e.1.1 < e.2.1 ∧ adj e.1 e.2 = true }
    let Occ := Finset.univ.filter (fun h : Fin numHost => occ h = true)
    (∑ I_seam : ∀ e : SeamIdx, Fin R → StrictPart (8 * (qSeam' e) ^ 2),
      ∏ h ∈ Occ, ∏ sp : Fin R, L_occ h (ctFun I_seam h sp)) =
    ∑ a_seam : ∀ e : SeamIdx, StrictPartPow R (R * (8 * (qSeam' e) ^ 2)),
      ∏ h ∈ Occ, ∏ sp : Fin R,
        ∑ T : Finset (Fin ν), α_cell h T *
          pfaffianList (cauchyPairEntry (Fin.append z_P ξ_P))
            (((T.sort (· ≤ ·)).map fun κ => (Fin.natAdd s_cell κ, 0)) ++
              (List.finRange s_cell).flatMap fun s =>
                ((if hs : s.1 < 1 + 100 * D then
                    match slotVert h ⟨s.1, hs⟩ with
                    | some v => (I_vert v sp).1
                    | none => ∅
                  else
                    match seamAt h ⟨s.1 - (1 + 100 * D), by omega⟩ with
                    | some e => (a_seam e).1 sp
                    | none => ∅).sort (· ≤ ·)).map fun m => (Fin.castAdd ν s, m)) := by
  intro s_cell ν SeamIdx Occ
  let s_vert : ℕ := 1 + 100 * D
  have hUnocc_slot : ∀ h, occ h = false → ∀ i : Fin s_vert, slotVert h i = none := by
    intro h hfalse i
    cases hslot : slotVert h i with
    | none => rfl
    | some v =>
      have := (hOcc_iff h).mpr ⟨v, hSlotVert_host h i v hslot⟩
      rw [hfalse] at this; exact (Bool.false_ne_true this).elim
  let α_10b (h : Fin numHost) : Finset (Fin ν) → K :=
    if occ h = true then α_cell h else α_zero
  let I_vert_10b (h : Fin numHost) (sp : Fin R) (i : Fin s_vert) : StrictPart (h_vert h i) :=
    match hslot : slotVert h i with
    | some v => ⟨(I_vert v sp).1, by rw [hh_vert_def, hslot]; exact (I_vert v sp).2⟩
    | none => ⟨∅, by rw [hh_vert_def, hslot]; simp⟩
  have hI_vert_val : ∀ h sp i, (I_vert_10b h sp i).1 =
      match slotVert h i with | some v => (I_vert v sp).1 | none => ∅ := by
    intro h sp i; dsimp only [I_vert_10b]
    split <;> rename_i hslot <;> simp [hslot]
  have hStep10b := local_conc_step10.2.1.2 K numHost g s_vert M_gen N_gen R
    hg (by omega) hMgen_pos hR adj hAdjSym hAdjIrr hDegG seamAt
    hSeamAt_inj hSeamAt_inc hSeamAt_surj h_vert h_seam
    (fun h i => by
      have := hCellValid_all h ⟨i.1, by omega⟩
      rw [hqCell_eq h ⟨i.1, by omega⟩, hh_cell_def, dif_pos i.2] at this
      exact this)
    (fun e => by rw [hh_seam_def e]; omega)
    (fun h => lt_of_eq_of_lt (Finset.sum_congr rfl fun r _ => by cases seamAt h r <;> rfl) (hSeamSum_lt h))
    (fun h => le_trans (le_of_eq (by
      congr 1; congr 1; congr 1
      exact Finset.sum_congr rfl fun r _ => by cases seamAt h r <;> rfl)) (hCellNmax h))
    z_P ξ_P hzP_inj hξP_inj hdisjP
    (fun h t =>
      if occ h = true then
        L_occ h (fun s => ⟨(t s).1, by
          rw [hqCell_eq h s, hh_cell_def h s]
          refine (t s).2.trans ?_
          by_cases hs : s.1 < s_vert
          · have hs' : s.1 < 1 + 100 * D := hs
            dsimp only; rw [dif_pos hs, dif_pos hs']
          · have hs' : ¬ s.1 < 1 + 100 * D := hs
            dsimp only; rw [dif_neg hs, dif_neg hs']
            cases seamAt h ⟨s.1 - s_vert, by omega⟩ <;> rfl⟩)
      else 1)
    α_10b ?_ I_vert_10b
  swap
  · intro h I hI_lt hI_card
    by_cases hocc : occ h = true
    · simp only [α_10b, if_pos hocc]
      rw [hα_cell h I hI_lt hI_card]
      split_ifs with h1 h2 h2
      · rfl
      · exfalso; apply h2; intro s; rw [h1 s, hqCell_eq h s, hh_cell_def h s]
        by_cases hs : s.1 < s_vert
        · have hs' : s.1 < 1 + 100 * D := hs
          rw [dif_pos hs, dif_pos hs']
        · have hs' : ¬ s.1 < 1 + 100 * D := hs
          rw [dif_neg hs, dif_neg hs']
          cases seamAt h ⟨s.1 - s_vert, by omega⟩ <;> rfl
      · exfalso; apply h1; intro s; rw [h2 s, hqCell_eq h s, hh_cell_def h s]
        by_cases hs : s.1 < s_vert
        · have hs' : s.1 < 1 + 100 * D := hs
          rw [dif_pos hs, dif_pos hs']
        · have hs' : ¬ s.1 < 1 + 100 * D := hs
          rw [dif_neg hs, dif_neg hs']
          cases seamAt h ⟨s.1 - s_vert, by omega⟩ <;> rfl
      · rfl
    · have hfalse : occ h = false := Bool.eq_false_iff.mpr hocc
      simp only [α_10b, if_neg hocc]
      rw [hα0_eq I hI_lt hI_card]
      have hcell0 : ∀ s : Fin s_cell, h_cell h s = 0 := by
        intro s; rw [hh_cell_def h s]
        by_cases hs : s.1 < 1 + 100 * D
        · rw [dif_pos hs, hh_vert_def, hUnocc_slot h hfalse ⟨s.1, hs⟩]
        · rw [dif_neg hs]
          cases hsm : seamAt h ⟨s.1 - (1 + 100 * D), by omega⟩ with
          | none => rfl
          | some e =>
            dsimp only; rw [hh_seam_def e, hUnocc_seam h hfalse e (hSeamAt_inc h _ e hsm)]; simp
      split_ifs with h1 h2 h2
      · rfl
      · exfalso; apply h2; intro s
        have h0 := hcell0 s; rw [hh_cell_def h s] at h0
        rw [h1 s, ← h0]
        by_cases hs : s.1 < s_vert
        · have hs' : s.1 < 1 + 100 * D := hs
          rw [dif_pos hs, dif_pos hs']
        · have hs' : ¬ s.1 < 1 + 100 * D := hs
          rw [dif_neg hs, dif_neg hs']
          cases seamAt h ⟨s.1 - s_vert, by omega⟩ <;> rfl
      · exfalso; apply h1; intro s
        have h0 := hcell0 s; rw [hh_cell_def h s] at h0
        rw [h2 s, ← h0]
        by_cases hs : s.1 < s_vert
        · have hs' : s.1 < 1 + 100 * D := hs
          rw [dif_pos hs, dif_pos hs']
        · have hs' : ¬ s.1 < 1 + 100 * D := hs
          rw [dif_neg hs, dif_neg hs']
          cases seamAt h ⟨s.1 - s_vert, by omega⟩ <;> rfl
      · rfl
  let eISeam : (∀ e : SeamIdx, Fin R → StrictPart (8 * (qSeam' e) ^ 2)) ≃
      (∀ e : SeamIdx, Fin R → StrictPart (h_seam e)) :=
    { toFun := fun f e sp => ⟨(f e sp).1, by rw [hh_seam_def e]; exact (f e sp).2⟩
      invFun := fun f e sp => ⟨(f e sp).1, by rw [← hh_seam_def e]; exact (f e sp).2⟩
      left_inv := fun _ => funext fun _ => funext fun _ => Subtype.ext rfl
      right_inv := fun _ => funext fun _ => funext fun _ => Subtype.ext rfl }
  let eASeam : (∀ e : SeamIdx, StrictPartPow R (R * h_seam e)) ≃
      (∀ e : SeamIdx, StrictPartPow R (R * (8 * (qSeam' e) ^ 2))) :=
    { toFun := fun f e => ⟨(f e).1, by rw [← hh_seam_def e]; exact (f e).2⟩
      invFun := fun f e => ⟨(f e).1, by rw [hh_seam_def e]; exact (f e).2⟩
      left_inv := fun _ => funext fun _ => Subtype.ext rfl
      right_inv := fun _ => funext fun _ => Subtype.ext rfl }
  refine Eq.trans ?_ (hStep10b.trans ?_)
  · refine Fintype.sum_equiv eISeam _ _ fun I_seam => ?_
    rw [← Finset.prod_subset (Finset.subset_univ Occ) fun h _ hnot => by
      have hf : occ h ≠ true := fun ht => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)
      simp [hf]]
    refine Finset.prod_congr rfl fun h hh => Finset.prod_congr rfl fun sp _ => ?_
    have hocc : occ h = true := (Finset.mem_filter.mp hh).2
    rw [if_pos hocc]
    congr 1; funext s; apply Subtype.ext
    dsimp only
    by_cases hs : s.1 < s_vert
    · simp only [dif_pos hs]
      let i : Fin (1 + 100 * D) := ⟨s.1, hs⟩
      have hs_eq : s = ⟨i.1, by omega⟩ := Fin.ext rfl
      conv_lhs => rw [hs_eq]
      rw [hct_vert I_seam h sp i, hI_vert_val h sp i]
    · simp only [dif_neg hs]
      let r : Fin g := ⟨s.1 - s_vert, by omega⟩
      have hs_eq : s = ⟨1 + 100 * D + r.1, by omega⟩ := Fin.ext (by dsimp [r, s_vert]; omega)
      conv_lhs => rw [hs_eq]
      rw [hct_seam I_seam h sp r]
      dsimp only [r]
      rcases Option.eq_none_or_eq_some (seamAt h ⟨s.1 - s_vert, by omega⟩) with hsm | ⟨e, hsm⟩
      · simp only [hsm]; split
        · rfl
        · rename_i e' hm; rw [hsm] at hm; cases hm
      · simp only [hsm]; split
        · rename_i hm; rw [hsm] at hm; cases hm
        · rename_i e' hm; rw [hsm] at hm; cases Option.some.inj hm; rfl
  · refine Fintype.sum_equiv eASeam _ _ fun a_seam => ?_
    rw [← Finset.prod_subset (Finset.subset_univ Occ) fun h _ hnot => by
      have hfalse : occ h = false := Bool.eq_false_iff.mpr fun ht =>
        hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)
      refine Finset.prod_eq_one fun sp _ => ?_
      have hocc_f : occ h ≠ true := by rw [hfalse]; simp
      simp only [α_10b, if_neg hocc_f]
      have heq0 := hα0_eq (fun _ => ∅) (fun _ _ hm => (Finset.notMem_empty _ hm).elim) (by simp)
      simp only [Finset.sum_empty, implies_true, ↓reduceIte] at heq0
      rw [← heq0]
      refine Finset.sum_congr rfl fun T _ => ?_
      congr 2; congr 1
      refine List.flatMap_congr fun s _ => ?_
      congr 1; congr 1
      by_cases hs : s.1 < s_vert
      · rw [dif_pos hs, hI_vert_val, hUnocc_slot h hfalse ⟨s.1, hs⟩]
      · rw [dif_neg hs]
        cases hsm : seamAt h ⟨s.1 - s_vert, by omega⟩ with
        | none => rfl
        | some e =>
          have hq0 : qSeam' e = 0 := hUnocc_seam h hfalse e (hSeamAt_inc h _ e hsm)
          have hsum0 : ∑ i ∈ (a_seam e).1 sp, (2 * i + 1) = 0 := by
            have hle : ∑ i ∈ (a_seam e).1 sp, (2 * i + 1) ≤
                ∑ sp' : Fin R, ∑ i ∈ (a_seam e).1 sp', (2 * i + 1) :=
              Finset.single_le_sum (f := fun sp' : Fin R => ∑ i ∈ (a_seam e).1 sp', (2 * i + 1))
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ sp)
            have htot : ∑ sp' : Fin R, ∑ i ∈ (a_seam e).1 sp', (2 * i + 1) = 0 := by
              rw [(a_seam e).2, hh_seam_def e, hq0]; simp
            omega
          exact strictPart_zero_eq_empty ⟨_, hsum0⟩]
    refine Finset.prod_congr rfl fun h hh => Finset.prod_congr rfl fun sp _ => ?_
    have hocc : occ h = true := (Finset.mem_filter.mp hh).2
    simp only [α_10b, if_pos hocc]
    refine Finset.sum_congr rfl fun T _ => ?_
    congr 2; congr 1
    refine List.flatMap_congr fun s _ => ?_
    congr 1; congr 1
    by_cases hs : s.1 < s_vert
    · have hs' : s.1 < 1 + 100 * D := hs
      rw [dif_pos hs, dif_pos hs', hI_vert_val]
    · have hs' : ¬ s.1 < 1 + 100 * D := hs
      rw [dif_neg hs, dif_neg hs']
      cases seamAt h ⟨s.1 - s_vert, by omega⟩ <;> rfl

end

/-! ## Top-level `solution` matching `SimpleOmega94.local_conc_step12c` -/

theorem solution :
    -- (12c.1) Step-6/Step-10a occupied-unoccupied split
    (∀ {K : Type} [Field K]
    {D g R numHost numCols nExt numVerts : ℕ}
    (adj : Fin numHost → Fin numHost → Bool)
    (col : Fin numHost → Fin numCols)
    (deg' extDeg : Fin numVerts → ℕ)
    (hostOf : Fin numVerts → Fin numHost)
    (locIdx : Fin numVerts → Fin (100 * D))
    (isAnchor : Fin numVerts → Bool)
    (inBundleW : Fin numVerts → Fin numVerts → ℕ)
    (vExtBit : ∀ v : Fin numVerts, Fin (extDeg v) → Fin nExt)
    (tables' : ∀ v : Fin numVerts, (Fin (deg' v) → Bool) → K)
    (x : Fin nExt → Bool)
    (encOfQ : ∀ q : ℕ, (Fin q → Bool) ↪ StrictPart (8 * q ^ 2))
    (locQ : Fin numCols → (Fin numCols → Bool) →
      (Fin (100 * D) → Bool) → (Fin (100 * D) → Bool) →
      (Fin (100 * D) → Fin numCols → Fin (100 * D) → ℕ) → Fin (1 + 100 * D + g) → ℕ)
    (locForm :
      ∀ (myCol : Fin numCols) (nbrPres : Fin numCols → Bool)
        (vPres vAnc : Fin (100 * D) → Bool)
        (Q_loc : Fin (100 * D) → Fin numCols → Fin (100 * D) → ℕ),
        (∀ s : Fin (1 + 100 * D + g),
          StrictPart (8 * (locQ myCol nbrPres vPres vAnc Q_loc s) ^ 2)) → K)
    (locVertBulk :
      ∀ (myDeg myExtDeg : ℕ) (myBW : Fin numCols → Fin (100 * D) → ℕ),
        ((Fin myDeg → Bool) → K) → (Fin myExtDeg → Bool) →
        (Fin (∑ c' : Fin numCols, ∑ j : Fin (100 * D), myBW c' j % R) → Bool) →
        (Fin R → StrictPart (8 * (∑ c' : Fin numCols, ∑ j : Fin (100 * D), myBW c' j / R) ^ 2)) → K)
    (gOcc : Fin numCols → (Fin numCols → Bool) → (Fin numCols → Bool) → K),
      let nbrOf (h : Fin numHost) (c' : Fin numCols) : Option (Fin numHost) :=
      @dite _ (∃ h' : Fin numHost, (h' = h ∨ adj h h' = true) ∧ col h' = c')
        (Classical.propDecidable _)
        (fun hex => some (Classical.choose hex)) (fun _ => none)
    let vertAt (h : Fin numHost) (i : Fin (100 * D)) : Option (Fin numVerts) :=
      @dite _ (∃ v : Fin numVerts, hostOf v = h ∧ locIdx v = i)
        (Classical.propDecidable _)
        (fun hex => some (Classical.choose hex)) (fun _ => none)
    let nbrPres (h : Fin numHost) (c' : Fin numCols) : Bool := (nbrOf h c').isSome
    let vPres (h : Fin numHost) (i : Fin (100 * D)) : Bool := (vertAt h i).isSome
    let vAnc (h : Fin numHost) (i : Fin (100 * D)) : Bool :=
      match vertAt h i with | none => false | some v => isAnchor v
    let occ (h : Fin numHost) : Bool := decide (∃ i : Fin (100 * D), vPres h i = true)
    let nbrOcc (h : Fin numHost) (c' : Fin numCols) : Bool :=
      match nbrOf h c' with | none => false | some h' => occ h'
    let inBundleW' (u v : Fin numVerts) : ℕ := ((inBundleW u v + R - 1) / R) * R
    let bwLoc (v : Fin numVerts) (c' : Fin numCols) (j : Fin (100 * D)) : ℕ :=
      match nbrOf (hostOf v) c' with
      | none => 0
      | some h' => match vertAt h' j with
        | none => 0
        | some u => inBundleW v u
    let bwLoc' (v : Fin numVerts) (c' : Fin numCols) (j : Fin (100 * D)) : ℕ :=
      ((bwLoc v c' j + R - 1) / R) * R
    let Q_loc (h : Fin numHost) (i : Fin (100 * D)) (c' : Fin numCols)
        (j : Fin (100 * D)) : ℕ :=
      match vertAt h i with
      | none => 0
      | some v => bwLoc' v c' j / R
    let qV' (v : Fin numVerts) : ℕ := ∑ u : Fin numVerts, inBundleW' v u / R
    let SeamIdx := { e : Fin numHost × Fin numHost // e.1.1 < e.2.1 ∧ adj e.1 e.2 = true }
    let qSeam' (e : SeamIdx) : ℕ :=
      ∑ v ∈ Finset.univ.filter (fun v => hostOf v = e.1.1),
        ∑ u ∈ Finset.univ.filter (fun u => hostOf u = e.1.2),
          inBundleW' v u / R
    let Occ := Finset.univ.filter (fun h : Fin numHost => occ h = true)
    let RemIdx := Σ p : { p : Fin numVerts × Fin numVerts // p.1.1 < p.2.1 },
      Fin (inBundleW' p.1.1 p.1.2 % R)
    ∀ (vRemEdge : ∀ v : Fin numVerts, Fin (∑ c', ∑ j,
        (match nbrOf (hostOf v) c' with
         | some h' => match vertAt h' j with | some u => inBundleW' v u | none => 0
         | none => 0) % R) → RemIdx)
      (hRemEmpty : IsEmpty RemIdx)
      (cellTuple :
        (∀ e : SeamIdx, Fin R → StrictPart (8 * (qSeam' e) ^ 2)) →
        (∀ v : Fin numVerts, Fin R → StrictPart (8 * (∑ c', ∑ j,
          (match nbrOf (hostOf v) c' with
           | some h' => match vertAt h' j with | some u => inBundleW' v u | none => 0
           | none => 0) / R) ^ 2)) →
        ∀ (h : Fin numHost) (_sp : Fin R) (s : Fin (1 + 100 * D + g)),
          StrictPart (8 * (locQ (col h) (nbrPres h) (vPres h) (vAnc h)
            (fun i c' j => match vertAt h i with
              | some v => (match nbrOf (hostOf v) c' with
                  | some h' => match vertAt h' j with | some u => inBundleW' v u | none => 0
                  | none => 0) / R
              | none => 0) s) ^ 2))
      (hbwLoc'_eq : ∀ v c' j,
        (match nbrOf (hostOf v) c' with
         | some h' => match vertAt h' j with | some u => inBundleW' v u | none => 0
         | none => 0) = bwLoc' v c' j)
      (hqV_eq : ∀ v, qV' v = ∑ c' : Fin numCols, ∑ j : Fin (100 * D), bwLoc' v c' j / R)
      (hQloc_eq : ∀ h,
        (fun i c' j => match vertAt h i with
          | some v => (match nbrOf (hostOf v) c' with
              | some h' => match vertAt h' j with | some u => inBundleW' v u | none => 0
              | none => 0) / R
          | none => 0) = Q_loc h)
      (hUnocc_locQ0 : ∀ h s,
        locQ (col h) (nbrPres h) (fun _ => false) (fun _ => false) (fun _ _ _ => 0) s = 0)
      (_hUnocc_data : ∀ h, occ h = false →
        vPres h = (fun _ => false) ∧ vAnc h = (fun _ => false) ∧ Q_loc h = (fun _ _ _ => 0))
      (_hStep10a_eq :
        (∏ h ∈ Finset.univ.filter (fun h : Fin numHost => occ h = false),
          (locForm (col h) (nbrPres h) (fun _ => false) (fun _ => false) (fun _ _ _ => 0)
            (fun s => ⟨(encOfQ 0 Fin.elim0).1, by
              rw [hUnocc_locQ0 h s]; exact (encOfQ 0 Fin.elim0).2⟩)) ^ R) =
        ∏ h ∈ Occ, (gOcc (col h) (nbrPres h) (nbrOcc h)) ^ R),
      (∑ I_seam : ∀ e : SeamIdx, Fin R → StrictPart (8 * (qSeam' e) ^ 2),
        ∑ I_vert : ∀ v : Fin numVerts, Fin R → StrictPart (8 * (∑ c', ∑ j,
            (match nbrOf (hostOf v) c' with
             | some h' => match vertAt h' j with | some u => inBundleW' v u | none => 0
             | none => 0) / R) ^ 2),
          (∏ v : Fin numVerts,
            locVertBulk (deg' v) (extDeg v)
              (fun c' j => match nbrOf (hostOf v) c' with
                | some h' => match vertAt h' j with | some u => inBundleW' v u | none => 0
                | none => 0)
              (tables' v) (fun p => x (vExtBit v p))
              (fun q => IsEmpty.elim hRemEmpty (vRemEdge v q)) (I_vert v)) *
          (∏ h : Fin numHost, ∏ sp : Fin R,
            locForm (col h) (nbrPres h) (vPres h) (vAnc h)
              (fun i c' j => match vertAt h i with
                | some v => (match nbrOf (hostOf v) c' with
                    | some h' => match vertAt h' j with | some u => inBundleW' v u | none => 0
                    | none => 0) / R
                | none => 0)
              (cellTuple I_seam I_vert h sp))) =
      (∏ h ∈ Occ, (gOcc (col h) (nbrPres h) (nbrOcc h)) ^ R) *
      ∑ I_vert : ∀ v : Fin numVerts, Fin R → StrictPart (8 * (qV' v) ^ 2),
        (∏ v : Fin numVerts,
          locVertBulk (deg' v) (extDeg v) (bwLoc' v) (tables' v)
            (fun p => x (vExtBit v p))
            (fun q => Fin.elim0 ⟨q.1, by
              have h0 : ∑ c' : Fin numCols, ∑ j : Fin (100 * D), bwLoc' v c' j % R = 0 := by
                refine Finset.sum_eq_zero fun c' _ => Finset.sum_eq_zero fun j _ => ?_
                dsimp only [bwLoc']; exact Nat.mul_mod_left _ _
              omega⟩)
            (fun sp => ⟨(I_vert v sp).1, by rw [← hqV_eq v]; exact (I_vert v sp).2⟩)) *
        (∑ I_seam : ∀ e : SeamIdx, Fin R → StrictPart (8 * (qSeam' e) ^ 2),
          ∏ h ∈ Occ, ∏ sp : Fin R,
            locForm (col h) (nbrPres h) (vPres h) (vAnc h) (Q_loc h)
              (fun s => ⟨(cellTuple I_seam
                (fun v sp => ⟨(I_vert v sp).1, by
                  have h1 : (∑ c', ∑ j, (match nbrOf (hostOf v) c' with
                    | some h' => match vertAt h' j with | some u => inBundleW' v u | none => 0
                    | none => 0) / R) = qV' v := by
                    rw [hqV_eq v]; refine Finset.sum_congr rfl fun c' _ =>
                      Finset.sum_congr rfl fun j _ => by rw [hbwLoc'_eq v c' j]
                  rw [h1]; exact (I_vert v sp).2⟩) h sp s).1, by
                rw [← hQloc_eq h]; exact (cellTuple I_seam _ h sp s).2⟩))) ∧
    -- (12c.2) Step-10b inner seam-factorization identity
    (∀ {K : Type} [Field K]
    {D g M_gen N_gen R numHost numVerts : ℕ}
    (_hg : 1 ≤ g) (_hMgen_pos : 1 ≤ M_gen) (_hR : 1 ≤ R)
    (adj : Fin numHost → Fin numHost → Bool)
    (_hAdjSym : ∀ u v, adj u v = adj v u)
    (_hAdjIrr : ∀ u, adj u u = false)
    (_hDegG : ∀ u, (Finset.univ.filter fun v => adj u v = true).card ≤ g)
    (hostOf : Fin numVerts → Fin numHost)
    (occ : Fin numHost → Bool)
    (qV' : Fin numVerts → ℕ)
    (qSeam' : { e : Fin numHost × Fin numHost // e.1.1 < e.2.1 ∧ adj e.1 e.2 = true } → ℕ)
    (seamAt : Fin numHost → Fin g → Option { e : Fin numHost × Fin numHost // e.1.1 < e.2.1 ∧ adj e.1 e.2 = true })
    (slotVert : Fin numHost → Fin (1 + 100 * D) → Option (Fin numVerts))
    (_hSlotVert_host : ∀ h i v, slotVert h i = some v → hostOf v = h)
    (h_vert : Fin numHost → Fin (1 + 100 * D) → ℕ)
    (_hh_vert_def : ∀ h i, h_vert h i = match slotVert h i with | some v => 8 * (qV' v) ^ 2 | none => 0)
    (h_seam : { e : Fin numHost × Fin numHost // e.1.1 < e.2.1 ∧ adj e.1 e.2 = true } → ℕ)
    (_hh_seam_def : ∀ e, h_seam e = 8 * (qSeam' e) ^ 2)
    (h_cell : Fin numHost → Fin (1 + 100 * D + g) → ℕ)
    (_hh_cell_def : ∀ h s, h_cell h s =
      if hs : s.1 < 1 + 100 * D then h_vert h ⟨s.1, hs⟩
      else match seamAt h ⟨s.1 - (1 + 100 * D), by omega⟩ with
        | none => 0
        | some e => h_seam e)
    (qCell : Fin numHost → Fin (1 + 100 * D + g) → ℕ)
    (_hqCell_eq : ∀ h s, qCell h s = h_cell h s)
    (L_occ : ∀ h : Fin numHost, (∀ s : Fin (1 + 100 * D + g), StrictPart (qCell h s)) → K)
    (z_P : Fin (1 + 100 * D + g) → K)
    (ξ_P : Fin ((1 + 100 * D + g) * M_gen) → K)
    (_hzP_inj : Function.Injective z_P) (_hξP_inj : Function.Injective ξ_P)
    (_hdisjP : ∀ i κ, z_P i ≠ ξ_P κ)
    (α_cell : Fin numHost → Finset (Fin ((1 + 100 * D + g) * M_gen)) → K)
    (α_zero : Finset (Fin ((1 + 100 * D + g) * M_gen)) → K)
    (I_vert : ∀ v : Fin numVerts, Fin R → StrictPart (8 * (qV' v) ^ 2))
    (ctFun :
      (∀ e : { e : Fin numHost × Fin numHost // e.1.1 < e.2.1 ∧ adj e.1 e.2 = true },
        Fin R → StrictPart (8 * (qSeam' e) ^ 2)) →
      ∀ (h : Fin numHost) (_sp : Fin R) (s : Fin (1 + 100 * D + g)),
        StrictPart (qCell h s))
    (_hct_vert : ∀ I_seam h sp (i : Fin (1 + 100 * D)),
      (ctFun I_seam h sp ⟨i.1, by omega⟩).1 =
        match slotVert h i with | some v => (I_vert v sp).1 | none => ∅)
    (_hct_seam : ∀ I_seam h sp (r : Fin g),
      (ctFun I_seam h sp ⟨1 + 100 * D + r.1, by omega⟩).1 =
        match seamAt h r with | some e => (I_seam e sp).1 | none => ∅)
    (_hOcc_iff : ∀ h, occ h = true ↔ ∃ v : Fin numVerts, hostOf v = h)
    (_hUnocc_seam : ∀ h, occ h = false → ∀ e, e.1.1 = h ∨ e.1.2 = h → qSeam' e = 0)
    (_hSeamAt_inj : ∀ h r₁ r₂, seamAt h r₁ = seamAt h r₂ → seamAt h r₁ ≠ none → r₁ = r₂)
    (_hSeamAt_inc : ∀ h r e, seamAt h r = some e → e.1.1 = h ∨ e.1.2 = h)
    (_hSeamAt_surj : ∀ e, (∃ r : Fin g, seamAt e.1.1 r = some e) ∧ (∃ r : Fin g, seamAt e.1.2 r = some e))
    (_hSeamSum_lt : ∀ h, (∑ r : Fin g, match seamAt h r with | none => 0 | some e => h_seam e) < 2 * M_gen)
    (_hCellNmax : ∀ h,
      (∑ i : Fin (1 + 100 * D), Nat.sqrt (h_vert h i)) +
      Nat.sqrt (g * ∑ r : Fin g, match seamAt h r with | none => 0 | some e => h_seam e) ≤ N_gen)
    (_hCellValid_all : ∀ h s, qCell h s % 2 = 0 ∧ qCell h s < 2 * M_gen)
    (_hα_cell : ∀ h (I : Fin (1 + 100 * D + g) → Finset ℕ),
      (∀ s, ∀ m ∈ I s, m < M_gen) → (∑ s : Fin (1 + 100 * D + g), (I s).card) ≤ N_gen →
      (∑ T : Finset (Fin ((1 + 100 * D + g) * M_gen)), α_cell h T *
        pfaffianList (cauchyPairEntry (Fin.append z_P ξ_P))
          (((T.sort (· ≤ ·)).map fun κ => (Fin.natAdd (1 + 100 * D + g) κ, 0)) ++
            (List.finRange (1 + 100 * D + g)).flatMap fun s =>
              ((I s).sort (· ≤ ·)).map fun m => (Fin.castAdd ((1 + 100 * D + g) * M_gen) s, m))) =
      if hEq : ∀ s : Fin (1 + 100 * D + g), (∑ m ∈ I s, (2 * m + 1)) = qCell h s then
        L_occ h (fun s => ⟨I s, hEq s⟩)
      else 0)
    (_hα0_eq : ∀ (I : Fin (1 + 100 * D + g) → Finset ℕ),
      (∀ s, ∀ m ∈ I s, m < M_gen) → (∑ s : Fin (1 + 100 * D + g), (I s).card) ≤ N_gen →
      (∑ T : Finset (Fin ((1 + 100 * D + g) * M_gen)), α_zero T *
        pfaffianList (cauchyPairEntry (Fin.append z_P ξ_P))
          (((T.sort (· ≤ ·)).map fun κ => (Fin.natAdd (1 + 100 * D + g) κ, 0)) ++
            (List.finRange (1 + 100 * D + g)).flatMap fun s =>
              ((I s).sort (· ≤ ·)).map fun m => (Fin.castAdd ((1 + 100 * D + g) * M_gen) s, m))) =
      if ∀ s : Fin (1 + 100 * D + g), (∑ m ∈ I s, (2 * m + 1)) = 0 then 1 else 0),
      let s_cell : ℕ := 1 + 100 * D + g
    let ν : ℕ := s_cell * M_gen
    let SeamIdx := { e : Fin numHost × Fin numHost // e.1.1 < e.2.1 ∧ adj e.1 e.2 = true }
    let Occ := Finset.univ.filter (fun h : Fin numHost => occ h = true)
    (∑ I_seam : ∀ e : SeamIdx, Fin R → StrictPart (8 * (qSeam' e) ^ 2),
      ∏ h ∈ Occ, ∏ sp : Fin R, L_occ h (ctFun I_seam h sp)) =
    ∑ a_seam : ∀ e : SeamIdx, StrictPartPow R (R * (8 * (qSeam' e) ^ 2)),
      ∏ h ∈ Occ, ∏ sp : Fin R,
        ∑ T : Finset (Fin ν), α_cell h T *
          pfaffianList (cauchyPairEntry (Fin.append z_P ξ_P))
            (((T.sort (· ≤ ·)).map fun κ => (Fin.natAdd s_cell κ, 0)) ++
              (List.finRange s_cell).flatMap fun s =>
                ((if hs : s.1 < 1 + 100 * D then
                    match slotVert h ⟨s.1, hs⟩ with
                    | some v => (I_vert v sp).1
                    | none => ∅
                  else
                    match seamAt h ⟨s.1 - (1 + 100 * D), by omega⟩ with
                    | some e => (a_seam e).1 sp
                    | none => ∅).sort (· ≤ ·)).map fun m => (Fin.castAdd ν s, m))) :=
  ⟨fun {_} _ {_ _ _ _ _ _ _} => part12d_step6_split,
   fun {_} _ {_ _ _ _ _ _ _} => part12d_step10b_inner⟩
