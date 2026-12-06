-- Prove2me | solution 1 for ssc_d1_retained_ports
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:58:13.657678+00:00
-- url     : https://prove2.me/submissions/fd6e280d-8d43-45a3-8d05-c173284c034f

import Definitions.hex_57.hex_e5.Def_SscChildNetwork
import Theorems.hex_c1.hex_1b.Thm_ssc_d1_port_owner


theorem solution {K : Type} [Fintype K] [DecidableEq K] {n a r l h : ℕ}
    (L : Ssc.D1.TileLayout K n a r) (lv : Fin l → Fin r) (rv : Fin h → Fin r)
    (lp : Fin l → List (Fin n)) (rp : Fin h → List (Fin n))
    (lr : ∀ v, ∀ e∈lp v, L.rowSide e=lv v) (rr : ∀ v, ∀ e∈rp v, L.colSide e=rv v)
    (lc : ((List.finRange l).flatMap lp).Perm (List.finRange n)) (rc : ((List.finRange h).flatMap rp).Perm (List.finRange n))
    (g : Fin r) :
    let V := Ssc.D1.TileLayout.OldVertices lv rv g
    let ports := L.retainedPorts lv rv lp rp lr rr g
    (((List.finRange (Fintype.card V)).flatMap (fun i => ports ((Fintype.equivFin V).symm i))).Perm (List.finRange (L.edgeCount g))) ∧
    (∀ v : {v : Fin l // lv v=g}, (ports (.inl v)).length=(lp v.val).length) ∧
    (∀ v : {v : Fin h // rv v=g}, (ports (.inr v)).length=(rp v.val).length) := by
  classical
  let V := Ssc.D1.TileLayout.OldVertices lv rv g
  let ports := L.retainedPorts lv rv lp rp lr rr g
  let number := Fintype.equivFin V
  let left := Ssc.D1.portOwner lp lc
  let right := Ssc.D1.portOwner rp rc
  have lh (v e) : left e=v ↔ e∈lp v := (ssc_d1_port_owner lp lc).1 v e
  have rh (v e) : right e=v ↔ e∈rp v := (ssc_d1_port_owner rp rc).1 v e
  let leftVertex (e : {x : Fin n // L.rowSide x=g}) : {v : Fin l // lv v=g} :=
    ⟨left e.val,(lr _ _ ((lh _ _).mp rfl)).symm.trans e.property⟩
  let rightVertex (e : {x : Fin n // L.colSide x=g}) : {v : Fin h // rv v=g} :=
    ⟨right e.val,(rr _ _ ((rh _ _).mp rfl)).symm.trans e.property⟩
  let parent (j : Fin (L.edgeCount g)) : V :=
    ((L.numberedPorts g) j).map leftVertex rightVertex
  have unique (j : Fin (L.edgeCount g)) (v : V) : j∈ports v ↔ parent j=v := by
    have arg {u} : (L.numberedPorts g).symm u=j ↔ u=L.numberedPorts g j :=
      ⟨fun eq => by simpa using congrArg (L.numberedPorts g) eq, fun eq => by rw [eq,Equiv.symm_apply_apply]⟩
    rcases eq : L.numberedPorts g j with e|e
    · cases v with
      | inl v =>
        change j∈List.map _ (lp v.val).attach ↔ (Sum.map leftVertex rightVertex ((L.numberedPorts g) j))=Sum.inl v
        simp only [eq,Sum.map_inl,Sum.inl.injEq,Subtype.ext_iff,List.mem_map,arg,List.mem_attach,true_and]
        change (∃ z : {z // z∈lp v.val}, z.val=e.val) ↔ left e.val=v.val
        rw [lh]
        exact ⟨fun ⟨z,eqz⟩ => eqz ▸ z.property, fun hz => ⟨⟨_,hz⟩,rfl⟩⟩
      | inr v =>
        change j∈List.map _ (rp v.val).attach ↔ (Sum.map leftVertex rightVertex ((L.numberedPorts g) j))=Sum.inr v
        simp [List.mem_map,arg,eq]
    · cases v with
      | inl v =>
        change j∈List.map _ (lp v.val).attach ↔ (Sum.map leftVertex rightVertex ((L.numberedPorts g) j))=Sum.inl v
        simp [List.mem_map,arg,eq]
      | inr v =>
        change j∈List.map _ (rp v.val).attach ↔ (Sum.map leftVertex rightVertex ((L.numberedPorts g) j))=Sum.inr v
        simp only [eq,Sum.map_inr,Sum.inr.injEq,Subtype.ext_iff,List.mem_map,arg,List.mem_attach,true_and]
        change (∃ z : {z // z∈rp v.val}, z.val=e.val) ↔ right e.val=v.val
        rw [rh]
        exact ⟨fun ⟨z,eqz⟩ => eqz ▸ z.property, fun hz => ⟨⟨_,hz⟩,rfl⟩⟩
  have nd (v : V) : (ports v).Nodup := by
    cases v with
    | inl v =>
      have ndp : (lp v.val).Nodup := (List.pairwise_flatMap.mp (lc.nodup_iff.mpr (List.nodup_finRange n))).1 v.val (List.mem_finRange _)
      apply List.Nodup.map _ (List.nodup_attach.mpr ndp)
      intro i j eq
      exact Subtype.ext (congrArg (fun z : {x : Fin n // L.rowSide x=g} => z.val) (Sum.inl.inj ((L.numberedPorts g).symm.injective eq)))
    | inr v =>
      have ndp : (rp v.val).Nodup := (List.pairwise_flatMap.mp (rc.nodup_iff.mpr (List.nodup_finRange n))).1 v.val (List.mem_finRange _)
      apply List.Nodup.map _ (List.nodup_attach.mpr ndp)
      intro i j eq
      exact Subtype.ext (congrArg (fun z : {x : Fin n // L.colSide x=g} => z.val) (Sum.inr.inj ((L.numberedPorts g).symm.injective eq)))
  let byIndex (i : Fin (Fintype.card V)) := ports (number.symm i)
  have allnd : ((List.finRange _).flatMap byIndex).Nodup := by
    apply List.pairwise_flatMap.mpr
    refine ⟨fun i _ => nd _,?_⟩
    apply (List.nodup_finRange _).imp
    intro i k diff x hx y hy eq
    exact diff (number.symm.injective (((unique x _).mp hx).symm.trans ((congrArg parent eq).trans ((unique y _).mp hy))))
  dsimp only
  refine ⟨(List.perm_ext_iff_of_nodup allnd (List.nodup_finRange _)).mpr ?_,?_,?_⟩
  · intro j
    refine iff_of_true (List.mem_flatMap.mpr ⟨number (parent j),List.mem_finRange _,?_⟩) (List.mem_finRange _)
    exact (unique j _).mpr ((number.symm_apply_apply _).symm)
  · intro v
    simp [Ssc.D1.TileLayout.retainedPorts,Ssc.D1.TileLayout.rowPortList]
  · intro v
    simp [Ssc.D1.TileLayout.retainedPorts,Ssc.D1.TileLayout.colPortList]
