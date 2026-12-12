-- Prove2me | solution 1 for FairDivisionGraph.TreeMMS.theorem_5_4
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-12T15:35:23.606114+00:00
-- url     : https://prove2.me/submissions/068ee7b8-1db3-4ff4-9ac5-3ecb0451e630

import Mathlib
import Definitions.hex_9b.hex_ea.Def_FairDivisionGraph_TreeMMS_Algorithm
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Definitions.hex_5b.hex_bd.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Iteration
import Definitions.hex_26.hex_1c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Membership
import Definitions.hex_f4.hex_b9.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Option
import Definitions.hex_09.hex_2b.Def_FairDivisionGraph_TreeMMS_Encoding
import Theorems.hex_ac.hex_e2.Thm_HypergraphUnreliability_FPRAS_finite_tm2_of_polyTime

set_option autoImplicit false
set_option maxHeartbeats 900000
namespace TreeGreedy
open FairDivisionGraph.TreeMMS SimpleGraph
open scoped Classical

/- Geometric facts on residual subtrees and finite extrema adapted from
   queelius, Prove2Me 99151917-5bd3-4473-b9f8-ec03d748cc3a (Apache-2.0). -/
lemma partition_lower_iff {m k : ℕ} (u : Fin m → ℝ) (P : Fin k → Finset (Fin m))
    (hk : 0 < k) (q : ℝ) : q ≤ partitionValue u P ↔ ∀ j,q ≤ value u (P j) := by
  classical
  let vals := Finset.univ.image (fun j => value u (P j))
  have hv : vals.Nonempty := ⟨value u (P ⟨0,hk⟩),Finset.mem_image.mpr ⟨⟨0,hk⟩,Finset.mem_univ _,rfl⟩⟩
  change q ≤ (if h : vals.Nonempty then vals.min' h else 0) ↔ _
  rw [dif_pos hv,Finset.le_min'_iff]
  constructor
  · intro h j
    exact h _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
  · intro h x hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    exact h j

lemma mms_attained {m k : ℕ} (G : SimpleGraph (Fin m)) (V : Finset (Fin m))
    (u : Fin m → ℝ) (hp : (partitions G V k).Nonempty) :
    ∃ P : Fin k → Finset (Fin m),ConnectedPartition G V P ∧ mms G V k u=partitionValue u P := by
  classical
  let vals := (partitions G V k).image (partitionValue u)
  have hv : vals.Nonempty := hp.image _
  have hm := Finset.max'_mem vals hv
  obtain ⟨P,hP,he⟩ := Finset.mem_image.mp hm
  refine ⟨P,(Finset.mem_filter.mp hP).2,?_⟩
  change (if h : vals.Nonempty then vals.max' h else 0)=partitionValue u P
  rw [dif_pos hv]
  exact he.symm

lemma value_mono {m : ℕ} (u : Fin m → ℝ) (hu : ∀ v,0 ≤ u v)
    (S T : Finset (Fin m)) (hST : S ⊆ T) : value u S ≤ value u T := by
  exact Finset.sum_le_sum_of_subset_of_nonneg hST (fun i hi hni => hu i)

lemma suffix_descendants {m : ℕ} (G : SimpleGraph (Fin m)) (V : Finset (Fin m))
    (r x v : (V : Set (Fin m))) (p : (G.induce (V : Set (Fin m))).Walk r x)
    (hp : p.IsPath) (hv : v ∈ p.support) :
    ∀ y ∈ (p.dropUntil v hv).support,y.val ∈ descendants G V r.val v.val := by
  classical
  intro y hy
  let pre := p.takeUntil v hv
  let post := p.dropUntil v hv
  let q := pre.append (post.takeUntil y hy)
  have he : q.append (post.dropUntil y hy)=p := by
    dsimp only [q,pre,post]
    rw [← Walk.append_assoc,Walk.take_spec,Walk.take_spec]
  have hq : q.IsPath := Walk.IsPath.of_append_left (by rw [he];exact hp)
  apply Finset.mem_filter.mpr
  refine ⟨y.property,r.property,y.property,q,hq,?_⟩
  apply List.mem_map.mpr
  refine ⟨v,?_,rfl⟩
  exact (Walk.mem_support_append_iff _ _).mpr (Or.inl pre.end_mem_support)
lemma descendants_connected {m : ℕ} (G : SimpleGraph (Fin m)) (V : Finset (Fin m))
    (r v : Fin m) : BundleConnected G (descendants G V r v) := by
  classical
  let D := descendants G V r v
  by_cases hD : D=∅
  · exact Or.inl hD
  have hne : D.Nonempty := Finset.nonempty_iff_ne_empty.mpr hD
  obtain ⟨x,hx⟩ := hne
  obtain ⟨hxV,hr,hxV',p,hp,hvp⟩ := Finset.mem_filter.mp hx
  obtain ⟨vv,hvv,hevv⟩ := List.mem_map.mp hvp
  have hvD : v ∈ D := by
    have hh := suffix_descendants G V ⟨r,hr⟩ ⟨x,hxV'⟩ vv p hp hvv vv (p.dropUntil vv hvv).start_mem_support
    simpa only [hevv] using hh
  apply Or.inr
  rw [connected_iff_exists_forall_reachable]
  refine ⟨⟨v,hvD⟩,?_⟩
  rintro ⟨y,hy⟩
  obtain ⟨hyV,hr',hyV',q,hq,hvq⟩ := Finset.mem_filter.mp hy
  obtain ⟨v',hv',hev'⟩ := List.mem_map.mp hvq
  let tail := q.dropUntil v' hv'
  let raw := tail.map (Embedding.induce (V : Set (Fin m))).toHom
  have hraw : ∀ z ∈ raw.support,z ∈ (D : Set (Fin m)) := by
    intro z hz
    change z ∈ (tail.map (Embedding.induce (V : Set (Fin m))).toHom).support at hz
    rw [Walk.support_map] at hz
    change z ∈ tail.support.map Subtype.val at hz
    obtain ⟨zz,hzz,rfl⟩ := List.mem_map.mp hz
    have hh := suffix_descendants G V ⟨r,hr'⟩ ⟨y,hyV'⟩ v' q hq hv' zz hzz
    change zz.val ∈ descendants G V r v
    simpa only [hev'] using hh
  have hw := raw.induce (D : Set (Fin m)) hraw
  have heStart : (⟨v'.val,hraw _ raw.start_mem_support⟩ : (D : Set (Fin m)))=⟨v,hvD⟩ := Subtype.ext hev'
  have heEnd : (⟨y,hraw _ raw.end_mem_support⟩ : (D : Set (Fin m)))=⟨y,hy⟩ := rfl
  exact ⟨hw.copy heStart heEnd⟩

lemma path_avoids_descendants {m : ℕ} (G : SimpleGraph (Fin m)) (V : Finset (Fin m))
    (ha : (G.induce (V : Set (Fin m))).IsAcyclic) (r x : (V : Set (Fin m))) (v : Fin m)
    (p : (G.induce (V : Set (Fin m))).Walk r x) (hp : p.IsPath)
    (hx : x.val ∉ descendants G V r.val v) :
    ∀ y ∈ p.support,y.val ∉ descendants G V r.val v := by
  classical
  intro y hy hyd
  obtain ⟨hyV,hr,hyV',q,hq,hvq⟩ := Finset.mem_filter.mp hyd
  change (G.induce (V : Set (Fin m))).Walk r y at q
  have he : q=p.takeUntil y hy := by
    have hh := (ha.subsingleton_path r y).elim ⟨q,hq⟩ ⟨p.takeUntil y hy,hp.takeUntil hy⟩
    exact congrArg Subtype.val hh
  rw [he] at hvq
  obtain ⟨vv,hvv,hval⟩ := List.mem_map.mp hvq
  apply hx
  exact Finset.mem_filter.mpr ⟨x.property,r.property,x.property,p,hp,
    List.mem_map.mpr ⟨vv,p.support_takeUntil_subset_support hy hvv,hval⟩⟩
lemma complement_connected {m : ℕ} (G : SimpleGraph (Fin m)) (V : Finset (Fin m))
    (ha : G.IsAcyclic) (hV : BundleConnected G V) (r v : Fin m) (hr : r ∈ V) :
    BundleConnected G (V \ descendants G V r v) := by
  classical
  let C := V \ descendants G V r v
  by_cases hC : C=∅
  · exact Or.inl hC
  have hc : (G.induce (V : Set (Fin m))).Connected := by
    rcases hV with h | h
    · simp [h] at hr
    · exact h
  obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr hC
  have hxV := (Finset.mem_sdiff.mp hx).1
  have hxD := (Finset.mem_sdiff.mp hx).2
  obtain ⟨px,hpx⟩ := hc.exists_isPath ⟨r,hr⟩ ⟨x,hxV⟩
  have hrD := path_avoids_descendants G V (ha.induce (V : Set (Fin m))) ⟨r,hr⟩ ⟨x,hxV⟩ v px hpx hxD ⟨r,hr⟩ px.start_mem_support
  have hrC : r ∈ C := Finset.mem_sdiff.mpr ⟨hr,hrD⟩
  apply Or.inr
  rw [connected_iff_exists_forall_reachable]
  refine ⟨⟨r,hrC⟩,?_⟩
  rintro ⟨y,hy⟩
  have hyV := (Finset.mem_sdiff.mp hy).1
  have hyD := (Finset.mem_sdiff.mp hy).2
  obtain ⟨q,hq⟩ := hc.exists_isPath ⟨r,hr⟩ ⟨y,hyV⟩
  let raw := q.map (Embedding.induce (V : Set (Fin m))).toHom
  have hraw : ∀ z ∈ raw.support,z ∈ (C : Set (Fin m)) := by
    intro z hz
    change z ∈ (q.map (Embedding.induce (V : Set (Fin m))).toHom).support at hz
    rw [Walk.support_map] at hz
    change z ∈ q.support.map Subtype.val at hz
    obtain ⟨zz,hzz,rfl⟩ := List.mem_map.mp hz
    exact Finset.mem_sdiff.mpr ⟨zz.property,
      path_avoids_descendants G V (ha.induce (V : Set (Fin m))) ⟨r,hr⟩ ⟨y,hyV⟩ v q hq hyD zz hzz⟩
  exact ⟨raw.induce (C : Set (Fin m)) hraw⟩
lemma univ_connected {m : ℕ} (G : SimpleGraph (Fin m)) (hG : G.Connected) :
    BundleConnected G (Finset.univ : Finset (Fin m)) := by
  apply Or.inr
  have hs : ((Finset.univ : Finset (Fin m)) : Set (Fin m))=Set.univ := by ext x;simp
  rw [hs]
  exact (G.induceUnivIso).connected_iff.mpr hG
lemma descendants_root {m : ℕ} (G : SimpleGraph (Fin m)) (V : Finset (Fin m))
    (hc : (G.induce (V : Set (Fin m))).Connected) (r : Fin m) (hr : r ∈ V) :
    descendants G V r r=V := by
  classical
  ext x
  constructor
  · exact fun h => (Finset.mem_filter.mp h).1
  · intro hx
    obtain ⟨p,hp⟩ := hc.exists_isPath ⟨r,hr⟩ ⟨x,hx⟩
    exact Finset.mem_filter.mpr ⟨hx,hr,hx,p,hp,List.mem_map.mpr ⟨⟨r,hr⟩,p.start_mem_support,rfl⟩⟩

lemma descendants_trans {m : ℕ} (G : SimpleGraph (Fin m)) (V : Finset (Fin m))
    (ha : G.IsAcyclic) (r v w x : Fin m) (hw : w ∈ descendants G V r v)
    (hx : x ∈ descendants G V r w) : x ∈ descendants G V r v := by
  classical
  obtain ⟨hwV,hr,hwV',p,hp,hvp⟩ := Finset.mem_filter.mp hw
  obtain ⟨hxV,hr',hxV',q,hq,hwq⟩ := Finset.mem_filter.mp hx
  obtain ⟨ww,hww,heww⟩ := List.mem_map.mp hwq
  subst w
  change (G.induce (V : Set (Fin m))).Walk ⟨r,hr⟩ ww at p
  have he : p=q.takeUntil ww hww := by
    have hh := ((ha.induce (V : Set (Fin m))).subsingleton_path ⟨r,hr⟩ ww).elim
      ⟨p,hp⟩ ⟨q.takeUntil ww hww,hq.takeUntil hww⟩
    exact congrArg Subtype.val hh
  rw [he] at hvp
  obtain ⟨vv,hvv,hevv⟩ := List.mem_map.mp hvp
  exact Finset.mem_filter.mpr ⟨hxV,hr',hxV',q,hq,
    List.mem_map.mpr ⟨vv,q.support_takeUntil_subset_support hww hvv,hevv⟩⟩
lemma child_excludes_parent {m : ℕ} (G : SimpleGraph (Fin m)) (V : Finset (Fin m))
    (ha : G.IsAcyclic) (r v w : Fin m) (hc : Child G V r v w) :
    v ∉ descendants G V r w := by
  classical
  intro hv
  obtain ⟨hwV,hr,hwV',p,hp,hvp⟩ := Finset.mem_filter.mp hc.2.1
  obtain ⟨hvV,hr',hvV',q,hq,hwq⟩ := Finset.mem_filter.mp hv
  obtain ⟨vv,hvv,hev⟩ := List.mem_map.mp hvp
  obtain ⟨ww,hww,hew⟩ := List.mem_map.mp hwq
  subst v
  subst w
  change (G.induce (V : Set (Fin m))).Walk ⟨r,hr⟩ ww at p
  change (G.induce (V : Set (Fin m))).Walk ⟨r,hr⟩ vv at q
  have hadj : (G.induce (V : Set (Fin m))).Adj ww vv := hc.1.symm
  have hh := (ha.induce (V : Set (Fin m))).ne_mem_support_of_support_of_adj_of_isPath hp hq hadj hvv
  exact hh hww
lemma child_card_lt {m : ℕ} (G : SimpleGraph (Fin m)) (V : Finset (Fin m))
    (ha : G.IsAcyclic) (r v w : Fin m) (hc : Child G V r v w) :
    (descendants G V r w).card < (descendants G V r v).card := by
  classical
  have hnot := child_excludes_parent G V ha r v w hc
  have hsub : descendants G V r w ⊆ descendants G V r v :=
    fun x hx => descendants_trans G V ha r v w x hc.2.1 hx
  obtain ⟨hwV,hr,hwV',p,hp,hvp⟩ := Finset.mem_filter.mp hc.2.1
  obtain ⟨vv,hvv,hev⟩ := List.mem_map.mp hvp
  subst v
  have hvD : vv.val ∈ descendants G V r vv.val :=
    Finset.mem_filter.mpr ⟨vv.property,hr,vv.property,p.takeUntil vv hvv,hp.takeUntil hvv,
      List.mem_map.mpr ⟨vv,(p.takeUntil vv hvv).end_mem_support,rfl⟩⟩
  exact Finset.card_lt_card (Finset.ssubset_def.mpr ⟨hsub,fun hback => hnot (hback hvD)⟩)
lemma path_boundary {U : Type*} (H : SimpleGraph U) (ha : H.IsAcyclic) (r v a b : U)
    (p : H.Walk r a) (hp : p.IsPath) (hvp : v ∈ p.support)
    (q : H.Walk r b) (hq : q.IsPath) (hvq : v ∉ q.support) (hab : H.Adj a b) : a=v := by
  classical
  have hna : a ∉ q.support := by
    intro haq
    have he : q.takeUntil a haq=p := by
      exact congrArg Subtype.val ((ha.subsingleton_path r a).elim ⟨_,hq.takeUntil haq⟩ ⟨p,hp⟩)
    exact hvq (q.support_takeUntil_subset_support haq (he.symm ▸ hvp))
  have he : p=q.concat hab.symm := by
    exact congrArg Subtype.val ((ha.subsingleton_path r a).elim ⟨p,hp⟩ ⟨_,hq.concat hna hab.symm⟩)
  rw [he,Walk.support_concat] at hvp
  have hv : v=a := by simpa using (List.mem_append.mp hvp).resolve_left hvq
  exact hv.symm
lemma descendant_boundary {m : ℕ} (G : SimpleGraph (Fin m)) (V : Finset (Fin m))
    (ha : G.IsAcyclic) (hconn : (G.induce (V : Set (Fin m))).Connected)
    (r v a b : Fin m) (haD : a ∈ descendants G V r v) (hbV : b ∈ V)
    (hbD : b ∉ descendants G V r v) (hab : G.Adj a b) : a=v := by
  classical
  obtain ⟨haV,hr,haV',p,hp,hvp⟩ := Finset.mem_filter.mp haD
  obtain ⟨vv,hvv,hev⟩ := List.mem_map.mp hvp
  obtain ⟨q,hq⟩ := hconn.exists_isPath ⟨r,hr⟩ ⟨b,hbV⟩
  have hvq : vv ∉ q.support := by
    intro hh
    exact hbD (Finset.mem_filter.mpr ⟨hbV,hr,hbV,q,hq,List.mem_map.mpr ⟨vv,hh,hev⟩⟩)
  have he := path_boundary (G.induce (V : Set (Fin m))) (ha.induce (V : Set (Fin m)))
    ⟨r,hr⟩ vv ⟨a,haV'⟩ ⟨b,hbV⟩ p hp hvv q hq hvq hab
  exact (congrArg Subtype.val he).trans hev
lemma child_boundary_parent {m : ℕ} (G : SimpleGraph (Fin m)) (V : Finset (Fin m))
    (ha : G.IsAcyclic) (hconn : (G.induce (V : Set (Fin m))).Connected)
    (r v w a b : Fin m) (hchild : Child G V r v w)
    (haD : a ∈ descendants G V r w) (hbV : b ∈ V)
    (hbD : b ∉ descendants G V r w) (hab : G.Adj a b) : b=v := by
  classical
  have hea := descendant_boundary G V ha hconn r w a b haD hbV hbD hab
  subst a
  obtain ⟨hwV,hr,hwV',p,hp,hvp⟩ := Finset.mem_filter.mp hchild.2.1
  obtain ⟨vv,hvv,hev⟩ := List.mem_map.mp hvp
  obtain ⟨q,hq⟩ := hconn.exists_isPath ⟨r,hr⟩ ⟨b,hbV⟩
  have hwq : (⟨w,hwV'⟩ : (V : Set (Fin m))) ∉ q.support := by
    intro hh
    exact hbD (Finset.mem_filter.mpr ⟨hbV,hr,hbV,q,hq,List.mem_map.mpr ⟨⟨w,hwV'⟩,hh,rfl⟩⟩)
  have hadj : (G.induce (V : Set (Fin m))).Adj ⟨b,hbV⟩ ⟨w,hwV'⟩ := hab.symm
  have he : p=q.concat hadj := by
    exact congrArg Subtype.val (((ha.induce (V : Set (Fin m))).subsingleton_path ⟨r,hr⟩ ⟨w,hwV'⟩).elim
      ⟨p,hp⟩ ⟨_,hq.concat hwq hadj⟩)
  have hvadj : (G.induce (V : Set (Fin m))).Adj ⟨w,hwV'⟩ vv := by
    change G.Adj w vv.val
    simpa only [hev] using hchild.1.symm
  have hvpen := (ha.induce (V : Set (Fin m))).eq_penultimate_of_adj_end hp hvadj hvv
  have hbpen : (⟨b,hbV⟩ : (V : Set (Fin m)))=p.penultimate := by rw [he,Walk.penultimate_concat]
  exact (congrArg Subtype.val (hbpen.trans hvpen.symm)).trans hev
lemma walk_in_child {m : ℕ} (G : SimpleGraph (Fin m)) (V P : Finset (Fin m))
    (ha : G.IsAcyclic) (hconn : (G.induce (V : Set (Fin m))).Connected)
    (r v w : Fin m) (hchild : Child G V r v w) (hPV : P ⊆ V) (hvP : v ∉ P)
    (x y : (P : Set (Fin m))) (p : (G.induce (P : Set (Fin m))).Walk x y) :
    x.val ∈ descendants G V r w → y.val ∈ descendants G V r w := by
  induction p with
  | nil => exact id
  | @cons a b c hab p ih =>
    intro haD
    apply ih
    by_contra hbD
    have he := child_boundary_parent G V ha hconn r v w a.val b.val hchild haD (hPV b.property) hbD hab
    exact hvP (he ▸ b.property)
lemma connected_part_in_child {m : ℕ} (G : SimpleGraph (Fin m)) (V P : Finset (Fin m))
    (ha : G.IsAcyclic) (hconn : (G.induce (V : Set (Fin m))).Connected)
    (r v w : Fin m) (hchild : Child G V r v w) (hPV : P ⊆ V) (hvP : v ∉ P)
    (hP : (G.induce (P : Set (Fin m))).Connected) (x : Fin m) (hxP : x ∈ P)
    (hxD : x ∈ descendants G V r w) : P ⊆ descendants G V r w := by
  intro y hy
  obtain ⟨p,hp⟩ := hP.exists_isPath ⟨x,hxP⟩ ⟨y,hy⟩
  exact walk_in_child G V P ha hconn r v w hchild hPV hvP ⟨x,hxP⟩ ⟨y,hy⟩ p hxD

lemma child_containing_vertex {m : ℕ} (G : SimpleGraph (Fin m)) (V : Finset (Fin m))
    (r v x : Fin m) (hx : x ∈ descendants G V r v) (hxv : x≠v) :
    ∃ w,Child G V r v w ∧ x ∈ descendants G V r w := by
  classical
  obtain ⟨hxV,hr,hxV',p,hp,hvp⟩ := Finset.mem_filter.mp hx
  obtain ⟨vv,hvv,hev⟩ := List.mem_map.mp hvp
  let tail := p.dropUntil vv hvv
  have hne : vv ≠ (⟨x,hxV'⟩ : (V : Set (Fin m))) := by
    intro he
    exact hxv ((congrArg Subtype.val he).symm.trans hev)
  have htail : ¬tail.Nil := Walk.not_nil_of_ne hne
  have hws : tail.snd ∈ tail.support := List.mem_of_mem_tail (tail.snd_mem_tail_support htail)
  have hwp : tail.snd ∈ p.support := p.support_dropUntil_subset_support hvv hws
  have hwD : tail.snd.val ∈ descendants G V r v := by
    have hh := suffix_descendants G V ⟨r,hr⟩ ⟨x,hxV'⟩ vv p hp hvv tail.snd hws
    simpa only [hev] using hh
  have hadj : G.Adj v tail.snd.val := by
    have hh := tail.adj_snd htail
    change G.Adj vv.val tail.snd.val at hh
    simpa only [hev] using hh
  refine ⟨tail.snd.val,⟨hadj,hwD,hadj.ne'⟩,?_⟩
  exact Finset.mem_filter.mpr ⟨hxV,hr,hxV',p,hp,List.mem_map.mpr ⟨tail.snd,hwp,rfl⟩⟩
lemma part_in_one_child {m : ℕ} (G : SimpleGraph (Fin m)) (V P : Finset (Fin m))
    (ha : G.IsAcyclic) (hconn : (G.induce (V : Set (Fin m))).Connected)
    (r v : Fin m) (hPV : P ⊆ V) (hvP : v ∉ P)
    (hP : (G.induce (P : Set (Fin m))).Connected) (x : Fin m) (hxP : x ∈ P)
    (hxD : x ∈ descendants G V r v) :
    ∃ w,Child G V r v w ∧ P ⊆ descendants G V r w := by
  have hxv : x≠v := by intro he;exact hvP (he ▸ hxP)
  obtain ⟨w,hw,hxw⟩ := child_containing_vertex G V r v x hxD hxv
  exact ⟨w,hw,connected_part_in_child G V P ha hconn r v w hw hPV hvP hP x hxP hxw⟩

abbrev Bundle (m : ℕ) := Finset (Fin m)
variable {m n k : ℕ} {G : SimpleGraph (Fin m)} {V B : Bundle m}
def Pack (G : SimpleGraph (Fin m)) (V : Bundle m) (k : ℕ) (p : Bundle m → Prop) :=
  ∃ P : Fin k → Bundle m, (∀ i, P i ⊆ V ∧ (P i).Nonempty ∧
    (G.induce (P i : Set (Fin m))).Connected ∧ p (P i)) ∧
    ∀ i j, i ≠ j → Disjoint (P i) (P j)
def Safe (G : SimpleGraph (Fin m)) (n : ℕ) (u : Fin m → ℝ) (B : Bundle m) :=
  ¬Pack G Finset.univ n (fun A => value u B < value u A)

lemma safe_mms {u : Fin m → ℝ} (hn : 0<n) (hu : ∀ v,0≤u v) (h : Safe G n u B) :
    mms G Finset.univ n u ≤ value u B := by
  by_cases hp : (partitions G Finset.univ n).Nonempty
  · obtain ⟨P,hP,he⟩ := mms_attained G _ u hp
    by_contra! hl
    have hv := (partition_lower_iff u P hn _).mp he.le
    exact h ⟨P,fun i => ⟨(hP.1 i).1,(hP.1 i).2.1,(hP.1 i).2.2,hl.trans_le (hv i)⟩,hP.2.1⟩
  · have hP : ¬((partitions G Finset.univ n).image (partitionValue u)).Nonempty := by simpa using hp
    rw [mms,dif_neg hP]
    exact Finset.sum_nonneg fun i _ => hu i

lemma safe_pack (G : SimpleGraph (Fin m)) (u : Fin m → ℝ) (hn : 0<n) (hm : n ≤ m) :
    Pack G Finset.univ n (Safe G n u) := by
  let F := Finset.univ.filter fun P : Fin n → Bundle m =>
    (∀ i, (P i).Nonempty ∧ (G.induce (P i : Set (Fin m))).Connected) ∧
      ∀ i j, i ≠ j → Disjoint (P i) (P j)
  have hf : F.Nonempty := by
    refine ⟨fun i => {Fin.castLE hm i},Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩⟩
    · intro i
      refine ⟨Finset.singleton_nonempty _,?_⟩
      rw [Finset.coe_singleton]
      exact Connected.of_subsingleton
    · intro i j hij
      simpa [Finset.disjoint_singleton] using hij
  obtain ⟨P,hP,he⟩ := Finset.exists_max_image F (partitionValue u) hf
  obtain ⟨hc,hd⟩ := (Finset.mem_filter.mp hP).2
  refine ⟨P,?_,hd⟩
  intro i
  refine ⟨Finset.subset_univ _,(hc i).1,(hc i).2,?_⟩
  rintro ⟨Q,hQ,hQ'⟩
  have hmax := he Q (Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun j => ⟨(hQ j).2.1,(hQ j).2.2.1⟩,hQ'⟩)
  have hmin := (partition_lower_iff u P hn _).mp le_rfl i
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ (fun j => value u (Q j))
    ⟨⟨0,hn⟩,Finset.mem_univ _⟩
  have hv := (partition_lower_iff u Q hn (value u (Q j))).mpr (fun l => hj _ (Finset.mem_univ l))
  exact not_lt.mpr (hv.trans (hmax.trans hmin)) (hQ j).2.2.2

lemma safe_mono {u : Fin m → ℝ} (hu : ∀ i,0 ≤ u i) (n : ℕ) (G : SimpleGraph (Fin m)) :
    Monotone (Safe G n u) := by
  intro S T hs hS
  rintro ⟨P,hP,hP'⟩
  exact hS ⟨P,fun i => ⟨(hP i).1,(hP i).2.1,(hP i).2.2.1,
    (value_mono u hu _ _ hs).trans_lt (hP i).2.2.2⟩,hP'⟩

lemma Pack.succ {p : Bundle m → Prop} (hB : B ⊆ V) (hc : (G.induce (B : Set (Fin m))).Connected)
    (hne : B.Nonempty) (hb : p B) (h : Pack G (V \ B) k p) : Pack G V (k+1) p := by
  obtain ⟨P,hP,hd⟩ := h
  refine ⟨Fin.cons B P,?_,?_⟩
  · intro i;cases i using Fin.cases with
    | zero => exact ⟨hB,hne,hc,hb⟩
    | succ i => exact ⟨(hP i).1.trans Finset.sdiff_subset,(hP i).2⟩
  · have ha (i : Fin k) : Disjoint (P i) B :=
      Finset.disjoint_left.mpr (fun v hv => (Finset.mem_sdiff.mp ((hP i).1 hv)).2)
    intro i j hne
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp only [Fin.cons_zero,Fin.cons_succ] at *
    · contradiction
    · exact (ha _).symm
    · exact ha _
    · exact hd _ _ (fun e => hne (congrArg Fin.succ e))

lemma Pack.drop {p : Bundle m → Prop} (h : Pack G V (k+1) p) (ha : G.IsAcyclic)
    (hc : (G.induce (V : Set (Fin m))).Connected)
    {r v : Fin m} (hp : Monotone p)
    (hne : ∀ w, Child G V r v w → ¬p (descendants G V r w)) :
    Pack G (V \ descendants G V r v) k p := by
  obtain ⟨P,hP,hd⟩ := h
  obtain ⟨i,hi⟩ : ∃ i : Fin (k+1),∀ j, j ≠ i → v ∉ P j := by
    by_cases h : ∃ i, v ∈ P i
    · obtain ⟨i,hi⟩ := h
      exact ⟨i,fun j hj => Finset.disjoint_right.mp (hd j i hj) hi⟩
    exact ⟨0, fun j _ hj => h ⟨j,hj⟩⟩
  refine ⟨fun j => P (i.succAbove j), fun j => ⟨?_,(hP _).2⟩,
    fun j l h => hd _ _ (Fin.succAbove_right_injective.ne h)⟩
  intro x hx
  have hs := hP (i.succAbove j)
  refine Finset.mem_sdiff.mpr ⟨hs.1 hx,?_⟩
  intro h
  obtain ⟨w,hw,hs'⟩ := part_in_one_child G V _ ha hc r v hs.1 (hi _ (Fin.succAbove_ne i j))
    hs.2.2.1 x hx h
  exact hne w hw (hp hs' hs.2.2.2)


/-- The common rule for a single packing and for allocating to different agents. -/
structure Cut (G : SimpleGraph (Fin m)) (V : Bundle m) (p : Bundle m → Prop)
    (r v : Fin m) : Prop where
  root : r ∈ V
  pivot : v ∈ V
  ok : p (descendants G V r v)
  minimal : ∀ w, Child G V r v w → ¬p (descendants G V r w)

lemma cut_exists {p : Bundle m → Prop} (hg : G.IsAcyclic)
    (hc : (G.induce (V : Set (Fin m))).Connected) (hv : p V) :
    ∀ r ∈ V, ∃ v, Cut G V p r v := by
  intro r hr
  let F := V.filter (fun v => p (descendants G V r v))
  have hne : F.Nonempty := ⟨r,Finset.mem_filter.mpr ⟨hr,by rw [descendants_root G V hc _ hr];exact hv⟩⟩
  obtain ⟨v,hv,hmin⟩ := Finset.exists_min_image F (fun w => (descendants G V r w).card) hne
  obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hv
  refine ⟨v,hr,h1,h2,?_⟩
  intro w hw hp
  have hh := hmin w (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw.2.1).1,hp⟩)
  exact not_lt.mpr hh (child_card_lt G V hg r v w hw)

lemma Pack.conn {p : Bundle m → Prop} (h : Pack G V k p)
    (hc : BundleConnected G V) (hk : 0<k) :
    (G.induce (V : Set (Fin m))).Connected := by
  apply hc.resolve_left
  obtain ⟨P,hP,_⟩ := h
  obtain ⟨v,hv⟩ := (hP ⟨0,hk⟩).2.1
  exact Finset.nonempty_iff_ne_empty.mp ⟨v,(hP _).1 hv⟩

lemma Pack.ok {p : Bundle m → Prop} (h : Pack G V k p) (hm : Monotone p) (hk : 0<k) : p V := by
  obtain ⟨P,hP,_⟩ := h
  exact hm (hP ⟨0,hk⟩).1 (hP _).2.2.2


noncomputable section
variable [NeZero m] [NeZero n]
def first (p : Fin m → Prop) := ((List.finRange m).filter p).headD 0

lemma first_ok {p : Fin m → Prop} (h : ∃ i,p i) : p (first p) := by
  let l := (List.finRange m).filter (fun i => decide (p i))
  have hne : l ≠ [] := by
    obtain ⟨i,hi⟩ := h
    have : i ∈ l := by simp [l,hi]
    exact List.ne_nil_of_mem this
  have hm : first p ∈ l := by
    change l.headD 0 ∈ l
    cases he : l <;> simp_all
  exact of_decide_eq_true (List.mem_filter.mp hm).2

def pickCut (G : SimpleGraph (Fin m)) (V : Bundle m) (p : Bundle m → Prop) : Fin m × Fin m :=
  let r := first (fun i => i ∈ V)
  (r, first (fun v => Cut G V p r v))

def piece (G : SimpleGraph (Fin m)) (V : Bundle m) (p : Bundle m → Prop) : Bundle m :=
  descendants G V (pickCut G V p).1 (pickCut G V p).2

lemma cut_ok {p : Bundle m → Prop} (hg : G.IsAcyclic) (hV : BundleConnected G V)
    (hne : V.Nonempty) (hp : p V) : Cut G V p (pickCut G V p).1 (pickCut G V p).2 := by
  have hr : first (fun i => i ∈ V) ∈ V := first_ok (p:=fun i => i ∈ V) hne
  exact first_ok (p:=fun v => Cut G V p _ v)
    (cut_exists hg (hV.resolve_left (Finset.nonempty_iff_ne_empty.mp hne)) hp _ hr)

lemma piece_ok {p : Bundle m → Prop} (hg : G.IsAcyclic) (hV : BundleConnected G V)
    (hne : V.Nonempty) (hp : p V) :
    p (piece G V p) ∧ (piece G V p).Nonempty ∧ BundleConnected G (V \ piece G V p) := by
  have h := cut_ok hg hV hne hp
  have hc := hV.resolve_left (Finset.nonempty_iff_ne_empty.mp hne)
  obtain ⟨q,hq⟩ := hc.exists_isPath ⟨_,h.root⟩ ⟨_,h.pivot⟩
  exact ⟨h.ok,⟨_,Finset.mem_filter.mpr ⟨h.pivot,h.root,h.pivot,q,hq,
    List.mem_map.mpr ⟨_,q.end_mem_support,rfl⟩⟩⟩,complement_connected _ _ hg hV _ _ h.root⟩

def prune (G : SimpleGraph (Fin m)) (p : Bundle m → Prop) (V : Bundle m) :=
  if p V then V \ piece G V p else ∅

lemma pack_succ {p : Bundle m → Prop} (hg : G.IsAcyclic) (hm : Monotone p) (hc : BundleConnected G V) :
    Pack G V (k+1) p ↔ V.Nonempty ∧ p V ∧ Pack G (prune G p V) k p := by
  constructor
  · intro h
    have hp := h.ok hm (by omega)
    have hn : V.Nonempty := by
      obtain ⟨i,hi⟩ := (h.conn hc (by omega)).nonempty.some
      exact ⟨i,hi⟩
    refine ⟨hn,hp,?_⟩
    rw [prune,if_pos hp]
    exact h.drop hg (h.conn hc (by omega)) hm (cut_ok hg hc hn hp).minimal
  · rintro ⟨hn,hp,h⟩
    rw [prune,if_pos hp] at h
    obtain ⟨hok,hne,_⟩ := piece_ok hg hc hn hp
    exact h.succ (Finset.filter_subset _ _) ((descendants_connected _ _ _ _).resolve_left
      (Finset.nonempty_iff_ne_empty.mp hne)) hne hok

lemma pack_test {p : Bundle m → Prop} (hg : G.IsAcyclic) (hm : Monotone p) (hc : BundleConnected G V) :
    Pack G V (k+1) p ↔ ((prune G p)^[k] V).Nonempty ∧ p ((prune G p)^[k] V) := by
  induction k generalizing V with
  | zero =>
    rw [pack_succ hg hm hc]
    exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,Fin.elim0,fun i => i.elim0,fun i => i.elim0⟩⟩
  | succ k ih =>
    rw [pack_succ hg hm hc,Function.iterate_succ_apply]
    have hs (i : ℕ) : (prune G p)^[i] (prune G p V) ⊆ prune G p V := by
      induction i with
      | zero => exact le_rfl
      | succ i ih =>
        rw [Function.iterate_succ_apply',prune]
        split
        · exact Finset.sdiff_subset.trans ih
        exact Finset.empty_subset _
    constructor
    · rintro ⟨hn,hp,h⟩
      apply (ih _).mp h
      rw [prune,if_pos hp];exact (piece_ok hg hc hn hp).2.2
    · intro h
      have hn := h.1.mono (hs k)
      have hp : p V := by by_contra hw; simp [prune,hw] at hn
      have hv := hn
      rw [prune,if_pos hp] at hv
      have hV := hv.mono Finset.sdiff_subset
      refine ⟨hV,hp,(ih ?_).mpr h⟩
      rw [prune,if_pos hp];exact (piece_ok hg hc hV hp).2.2


abbrev State (m n : ℕ) := Bundle m × Bundle n × (Fin n → Bundle m)
def start (m n : ℕ) : State m n := (Finset.univ,Finset.univ,fun _ => ∅)
def many (p : Fin n → Bundle m → Prop) (A : Bundle n) (B : Bundle m) := ∃ i ∈ A, p i B

def step (G : SimpleGraph (Fin m)) (p : Fin n → Bundle m → Prop) (s : State m n) : State m n :=
  let B := piece G s.1 (many p s.2.1)
  let i := first (fun i => i ∈ s.2.1 ∧ p i B)
  (s.1 \ B,s.2.1.erase i,Function.update s.2.2 i B)

structure Inv (G : SimpleGraph (Fin m)) (p : Fin n → Bundle m → Prop) (s : State m n) : Prop where
  conn : BundleConnected G s.1
  pack : ∀ i ∈ s.2.1, Pack G s.1 s.2.1.card (p i)
  valid : Valid G s.2.2
  good : ∀ i ∉ s.2.1, p i (s.2.2 i)
  untouched : ∀ i, Disjoint (s.2.2 i) s.1

lemma preserve {p : Fin n → Bundle m → Prop} (hg : G.IsAcyclic) (hm : ∀ i, Monotone (p i))
    {s : State m n} (h : Inv G p s) (hne : s.2.1.Nonempty) :
    Inv G p (step G p s) ∧ (step G p s).2.1.card+1=s.2.1.card := by
  obtain ⟨j,hj⟩ := hne
  have hpos := Finset.card_pos.mpr (show s.2.1.Nonempty from ⟨j,hj⟩)
  have hc := (h.pack _ hj).conn h.conn hpos
  have hV : s.1.Nonempty := by obtain ⟨r,hr⟩ := hc.nonempty.some;exact ⟨r,hr⟩
  let q := many p s.2.1
  have hq : q s.1 := ⟨_,hj,(h.pack _ hj).ok (hm j) hpos⟩
  have ht := cut_ok hg h.conn hV hq
  obtain ⟨hb,_,hc'⟩ := piece_ok hg h.conn hV hq
  let B := piece G s.1 q
  let i := first (fun i => i ∈ s.2.1 ∧ p i B)
  obtain ⟨hi,hok⟩ : i ∈ s.2.1 ∧ p i B := first_ok (p:=fun i => i ∈ s.2.1 ∧ p i B) hb
  have hcard : (s.2.1.erase i).card+1=s.2.1.card := by rw [Finset.card_erase_of_mem hi];omega
  have hs : B ⊆ s.1 := Finset.filter_subset _ _
  have hd (j : Fin n) := Disjoint.mono_right hs (h.untouched j)
  change Inv G p (s.1 \ B,s.2.1.erase i,Function.update s.2.2 i B) ∧ _
  refine ⟨⟨hc',?_,⟨?_,?_⟩,?_,?_⟩,hcard⟩ <;> dsimp only
  · intro l hl
    have h₁ := Finset.mem_of_mem_erase hl
    have he := h.pack _ h₁
    rw [←hcard] at he
    exact he.drop hg hc (hm l) (fun w hw hl' => ht.minimal w hw ⟨l,h₁,hl'⟩)
  · intro l;by_cases hl : l=i
    · rw [hl,Function.update_self];exact descendants_connected _ _ _ _
    rw [Function.update_of_ne hl];exact h.valid.1 l
  · intro a b hab
    by_cases ha : a=i
    · subst a;rw [Function.update_self,Function.update_of_ne hab.symm];exact (hd b).symm
    rw [Function.update_of_ne ha]
    by_cases hb : b=i
    · rw [hb,Function.update_self];exact hd a
    rw [Function.update_of_ne hb];exact h.valid.2 a b hab
  · intro l hl;by_cases he : l=i
    · rw [he,Function.update_self];exact hok
    rw [Function.update_of_ne he];exact h.good l (fun h' => hl (Finset.mem_erase.mpr ⟨he,h'⟩))
  · intro l;by_cases he : l=i
    · rw [he,Function.update_self];exact Finset.disjoint_left.mpr (fun _ h₁ h₂ => (Finset.mem_sdiff.mp h₂).2 h₁)
    rw [Function.update_of_ne he];exact Disjoint.mono_right Finset.sdiff_subset (h.untouched _)

def assign (G : SimpleGraph (Fin m)) (u : Fin n → Fin m → ℝ) :=
  ((step G (fun i => Safe G n (u i)))^[n] (start m n)).2.2

lemma assign_ok (G : SimpleGraph (Fin m)) (u : Fin n → Fin m → ℝ)
    (hu : IsCFD u) (hg : G.IsTree) : IsMMS G u (assign G u) := by
  let p := fun i => Safe G n (u i)
  let s (j : ℕ) := (step G p)^[j] (start m n)
  have h (j : ℕ) (hj : j ≤ n) : Inv G p (s j) ∧ (s j).2.1.card + j = n := by
    induction j with
    | zero =>
      refine ⟨⟨univ_connected _ hg.1,?_,?_,?_,?_⟩,?_⟩
      · intro i _;simp only [s,Function.iterate_zero_apply,start,Finset.card_univ,Fintype.card_fin]
        exact safe_pack _ _ hu.1 hu.2.1
      · exact ⟨fun _ => Or.inl rfl,fun _ _ _ => Finset.disjoint_empty_left _⟩
      · intro i hi;exact absurd (Finset.mem_univ i) hi
      · exact fun _ => Finset.disjoint_empty_left _
      · simp [s,start]
    | succ j ih =>
      obtain ⟨h1,h2⟩ := ih (by omega)
      obtain ⟨h3,h4⟩ := preserve hg.2 (fun i => safe_mono (hu.2.2.1 i) n G) h1
        (Finset.card_pos.mp (by omega))
      rw [show s (j+1) = step G p (s j) from Function.iterate_succ_apply' _ _ _]
      change (step G p (s j)).2.1.card+1=(s j).2.1.card at h4
      exact ⟨h3,by omega⟩
  obtain ⟨h₁,h₂⟩ := h n le_rfl
  have he : (s n).2.1=∅ := Finset.card_eq_zero.mp (by omega)
  exact ⟨h₁.valid,fun i => safe_mms hu.1 (hu.2.2.1 i) (h₁.good i (by rw [he];simp))⟩
end
end TreeGreedy


set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace TrPT
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
open scoped Classical
local notation "Poly" => ComputableTidilyInPolyTime
abbrev Bits := List Bool
abbrev Enc (α : Type) := α ↪ Bits
structure Src (ι : Type) where
  α : Type
  e : Enc α
  x : ι → α

variable {ι κ α β γ : Type}
def C (D : Src ι) (e : Enc β) (g : ι → β) : Prop :=
  ∃ f : D.α → β, Poly f D.e e ∧ ∀ i, f (D.x i) = g i
abbrev U (D : Src ι) := C D encUnary
abbrev B (D : Src ι) := C D encBits
abbrev T (D : Src ι) (p : ι → Prop) := C D encBool (fun i => decide (p i))

variable {D : Src ι} {e : Enc α} {f : ι → α} {e' : Enc β} {g : ι → β}

lemma C.id (D : Src ι) : C D D.e D.x := ⟨_,id',fun _ => rfl⟩
lemma C.const (a : α) : C D e (fun _ => a) := ⟨_,ComputableTidilyInPolyTime.const a,fun _ => rfl⟩
lemma C.congr (h : C D e f) {f' : ι → α} (he : ∀ i, f i=f' i) : C D e f' := funext he ▸ h
lemma C.pair (h : C D e f) (k : C D e' g) : C D (encPair e e') (fun i => (f i,g i)) := by
  obtain ⟨F,hF,hF'⟩ := h
  obtain ⟨G,hG,hG'⟩ := k
  exact ⟨_,hF.prod hG,fun i => Prod.ext (hF' i) (hG' i)⟩
lemma C.map (h : C D e f) {F : α → β} (hF : Poly F e e') :
    C D e' (fun i => F (f i)) := by
  obtain ⟨G,hG,hG'⟩ := h
  exact ⟨_,hF.comp hG,fun i => congrArg F (hG' i)⟩
lemma C.pull (h : C D e f) {E : Src κ} {z : κ → ι} (hz : C E D.e (fun j => D.x (z j))) :
    C E e (fun j => f (z j)) := by
  obtain ⟨F,hF,hF'⟩ := h
  exact (hz.map hF).congr (fun _ => hF' _)
def extend (D : Src ι) (s : ι → Type) (e : Enc α) (r : ∀ i, s i → α) : Src (Σ i,s i) :=
  ⟨D.α × α,encPair D.e e,fun j => (D.x j.1,r j.1 j.2)⟩
variable {s : ι → Type} {r : ∀ i, s i → β}
lemma C.up (h : C D e f) :
    C (extend D s e' r) e (fun j => f j.1) := by
  obtain ⟨F,hF,hF'⟩ := h
  exact ⟨_,hF.comp (fst D.e e'),fun j => hF' _⟩
lemma last (D : Src ι) (s : ι → Type) (e : Enc α) (r : ∀ i, s i → α) :
    C (extend D s e r) e (fun j => r j.1 j.2) :=
  ⟨_,snd D.e e,fun _ => rfl⟩


variable {p q : ι → Prop} {l m : ι → ℕ}
lemma C.and (hp : T D p) (hq : T D q) : T D (fun i => p i ∧ q i) :=
  ((hp.pair hq).map bool_and).congr (by intro i;simp)
lemma C.or (hp : T D p) (hq : T D q) : T D (fun i => p i ∨ q i) :=
  ((hp.pair hq).map bool_or).congr (by intro i;simp)
lemma C.not (hp : T D p) : T D (fun i => ¬p i) :=
  (hp.map bool_not).congr (by intro i;simp)
lemma C.imp (hp : T D p) (hq : T D q) : T D (fun i => p i → q i) :=
  (hp.not.or hq).congr (by intro i;simp [imp_iff_not_or])
lemma C.cond (hp : T D p) (hf : C D e f) {f' : ι → α} (hg : C D e f') :
    C D e (fun i => if p i then f i else f' i) := by
  obtain ⟨F,hF,hF'⟩ := hf
  obtain ⟨G,hG,hG'⟩ := hg
  obtain ⟨P,hP,hP'⟩ := hp
  exact ⟨_,hP.ite' hF hG,fun i => by simp [hP',hF',hG']⟩
lemma C.le (hl : U D l) (hm : U D m) : T D (fun i => l i ≤ m i) :=
  ((hl.pair hm).map unary_le).congr (by intro i;by_cases h:l i ≤ m i <;> simp [h])
lemma C.eq (hl : U D l) (hm : U D m) : T D (fun i => l i = m i) :=
  ((hl.le hm).and (hm.le hl)).congr (by intro i;simp [le_antisymm_iff])
lemma C.mul (hl : U D l) (hm : U D m) : U D (fun i => l i * m i) :=
  (hl.pair hm).map unary_mul
lemma C.add (hl : U D l) (hm : U D m) : U D (fun i => l i + m i) :=
  (hl.pair hm).map unary_add
lemma C.sub (hl : U D l) (hm : U D m) : U D (fun i => l i - m i) :=
  (hl.pair hm).map unary_sub
lemma C.lookup {v : ι → List α} (hv : C D (encList e) v) (hl : U D l) (d : α) :
    C D e (fun i => (v i).getD (l i) d) :=
  (hv.pair hl).map (listGetD d)
lemma C.bit {v : ι → Bits} (hv : B D v) (hl : U D l) :
    C D encBool (fun i => (v i).getD (l i) false) :=
  (hv.pair hl).map (listGetD false)

abbrev index (D : Src ι) (m : ι → ℕ) := extend D (fun i => Fin (m i)) encUnary (fun _ j => j.val)
lemma index_last (D : Src ι) (m : ι → ℕ) : U (index D m) (fun i => i.2.val) :=
  last _ _ _ _

lemma C.tabs {a : ∀ i, Fin (m i) → α} (hm : U D m)
    (ha : C (index D m) e (fun j => a j.1 j.2)) :
    C D (encList e) (fun i => List.ofFn (a i)) := by
  obtain ⟨M,hM,hM'⟩ := hm
  obtain ⟨F,hF,hF'⟩ := ha
  have h := mapWithInput (encA:=encUnary) (f:=fun x n => F (x,n))
    (range.comp hM) hF
  refine ⟨_,h,?_⟩
  intro i
  simp only [Function.comp_apply,hM',List.ofFn_eq_map]
  have hval (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by apply List.ext_getElem <;> simp
  rw [←hval,List.map_map]
  exact List.map_congr_left (fun j _ => hF' ⟨i,j⟩)
lemma C.some {a : ∀ i, Fin (m i) → Prop} (hm : U D m)
    (ha : T (index D m) (fun j => a j.1 j.2)) :
    T D (fun i => ∃ j,a i j) := by
  have h := hm.tabs (a:=fun i j => decide (a i j)) ha
  apply (h.map (bitsAnyWithInput (test:=fun _ b => b) (list:=fun x => x) listToBits (snd _ _))).congr
  intro i;apply Bool.eq_iff_iff.mpr;simp [List.mem_ofFn]


lemma C.all {a : ∀ i, Fin (m i) → Prop} (hm : U D m)
    (ha : T (index D m) (fun j => a j.1 j.2)) :
    T D (fun i => ∀ j,a i j) := by
  apply (hm.some (a:=fun i j => ¬a i j) ha.not).not.congr
  intro i;apply Bool.eq_iff_iff.mpr;simp

lemma C.repeat {b : ι → ℕ} {z : ∀ i,s i} {step : ∀ i,s i → s i}
    (hm : U D m) (hb : U D b)
    (hsize : ∀ i a, (e' (r i a)).length ≤ b i)
    (hz : C D e' (fun i => r i (z i)))
    (hs : C (extend D s e' r) e' (fun j => r j.1 (step j.1 j.2))) :
    C D e' (fun i => r i ((step i)^[m i] (z i))) := by
  obtain ⟨M,hM,hM'⟩ := hm
  obtain ⟨Z,hZ,hZ'⟩ := hz
  obtain ⟨F,hF,hF'⟩ := hs
  obtain ⟨L,hL,hL'⟩ := hb
  let T := fun (x : D.α) (a : β) =>
    if (e' (F (x,a))).length ≤ L x then F (x,a) else a
  have hlen := length_bits.comp ((encode e').comp hF)
  have htest := unary_le.comp (hlen.prod (hL.comp (fst D.e e')))
  have hT : Poly (fun p : D.α × β => T p.1 p.2) (encPair D.e e') e' := by
    have HH : Poly (fun p : D.α × β => if decide ((e' (F p)).length ≤ L p.1) = true then F p else p.2) (encPair D.e e') e' := htest.ite' hF (snd D.e e')
    simpa [T] using HH
  have hstate (x : D.α) (k : ℕ) : (e' ((T x)^[k] (Z x))).length ≤ L x + (e' (Z x)).length := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      unfold T
      split
      · omega
      exact ih
  have hiter := iterateWith (step:=T) (id' (encIn:=D.e)) hM hZ hT
    (hL.polyBounded.add hZ.polyBounded_length) (fun x k _ => hstate x k)
  refine ⟨_,hiter,?_⟩
  intro i
  dsimp only [id_eq]
  rw [hM']
  generalize m i = k
  induction k with
  | zero => exact hZ' _
  | succ k ih =>
    have h (a : s i) : F (D.x i,r i a) = r i (step i a) := hF' ⟨i,a⟩
    rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply' (step i)]
    unfold T; rw [h,hL',if_pos (hsize _ _)]

def row {n : ℕ} (S : Finset (Fin n)) : Bits := List.ofFn (fun j => decide (j ∈ S))


abbrev R (D : Src ι) {m : ι → ℕ} (S : ∀ i,Finset (Fin (m i))) := B D (fun i => row (S i))
abbrev F (D : Src ι) {m : ι → ℕ} (v : ∀ i, Fin (m i)) := U D (fun i => (v i).val)

variable {S A : ∀ i,Finset (Fin (m i))} {v w : ∀ i, Fin (m i)}
lemma C.mem (hv : F D v) (hS : R D S) : T D (fun i => v i ∈ S i) := by
  apply (hS.bit hv).congr
  intro i
  apply Bool.eq_iff_iff.mpr
  simp [List.getD_eq_getElem?_getD,row,(v i).isLt]

lemma C.fe (hv : F D v) (hw : F D w) : T D (fun i => v i=w i) := by
  apply (hv.eq hw).congr
  intro i;apply Bool.eq_iff_iff.mpr;simp [Fin.ext_iff]

lemma C.introR (hm : U D m) (h : T (index D m) (fun i => i.2 ∈ S i.1)) : R D S := by
  apply ((hm.tabs (a:=fun i j => decide (j ∈ S i)) (h.congr (by intro i;apply Bool.eq_iff_iff.mpr;simp))).map listToBits).congr
  intro i;rfl
lemma C.sdiff (hm : U D m) (hs : R D S) (ha : R D A) : R D (fun i => S i \ A i) := by
  apply hm.introR
  apply (((index_last D m).mem hs.up).and ((index_last D m).mem ha.up).not).congr
  intro i;apply Bool.eq_iff_iff.mpr;simp
lemma C.erase (hm : U D m) (hs : R D S) (hv : F D v) : R D (fun i => (S i).erase (v i)) := by
  apply hm.introR
  apply (((index_last D m).fe hv.up).not.and ((index_last D m).mem hs.up)).congr
  intro i;apply Bool.eq_iff_iff.mpr;simp
lemma C.univ (hm : U D m) : R D (fun i => (Finset.univ : Finset (Fin (m i)))) := by
  apply hm.introR
  apply (C.const true).congr
  simp
lemma C.empty (hm : U D m) : R D (fun i => (∅ : Finset (Fin (m i)))) := by
  apply hm.introR
  apply (C.const false).congr
  simp
lemma C.nonempty (hm : U D m) (hs : R D S) : T D (fun i => (S i).Nonempty) :=
  hm.some (a:=fun i j => j ∈ S i) ((index_last D m).mem hs.up)

lemma C.ifR (hp : T D p) (hs : R D S) (ha : R D A) :
    R D (fun i => if p i then S i else A i) := by
  apply (hp.cond hs ha).congr
  intro i;by_cases h : p i <;> simp [h]

lemma C.each (hm : U D m) {g : ∀ i,Fin (m i) → α}
    (ha : C (index D m) e (fun j => g j.1 j.2)) (hv : F D v) (d : α) :
    C D e (fun i => g i (v i)) := by
  apply ((hm.tabs (a:=g) ha).lookup hv d).congr
  intro i
  simp [List.getD_eq_getElem?_getD,(v i).isLt]



lemma C.first [∀ i,NeZero (m i)] (hm : U D m) {a : ∀ i, Fin (m i) → Prop}
    (ha : T (index D m) (fun i => a i.1 i.2)) :
    F D (fun i => ((List.finRange (m i)).filter (a i)).headD 0) := by
  obtain ⟨M,hM,hM'⟩ := hm
  obtain ⟨F,hF,hF'⟩ := ha
  have h := filterWithInput (encA:=encUnary) (test:=fun x j => F (x,j)) (range.comp hM) hF
  refine ⟨_,listHeadDWithInput 0 h,?_⟩
  intro i
  simp only [Function.comp_apply,hM']
  have hval (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by apply List.ext_getElem <;> simp
  rw [←hval,List.filter_map,←List.headD_map (f:=@Fin.val (m i))]
  congr 2
  apply List.filter_congr
  intro j _
  exact hF' ⟨i,j⟩

end TrPT

namespace TrPT
open TreeGreedy FairDivisionGraph.TreeMMS SimpleGraph
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

section Flood
variable {m : ℕ} (G : SimpleGraph (Fin m)) (V H : Bundle m) (r : Fin m)
def expand (S : Bundle m) : Bundle m :=
  V.filter fun x => x ∈ H ∧ (x = r ∨ ∃ y ∈ S, G.Adj y x)
def flood := (expand G V H r)^[m] ∅


lemma flood_to {k : ℕ} (x : Fin m) (h : x ∈ (expand G V H r)^[k] ∅) :
    ∃ (hr : r ∈ V) (hx : x ∈ V)
      (p : (G.induce (V : Set (Fin m))).Walk ⟨r,hr⟩ ⟨x,hx⟩),
      p.IsPath ∧ ∀ y ∈ p.support,y.val ∈ H := by
  induction k generalizing x with
  | zero => simp at h
  | succ k ih =>
    rw [Function.iterate_succ_apply'] at h
    obtain ⟨hx,hx',he|⟨z,hz,hzx⟩⟩ := Finset.mem_filter.mp h
    · subst r;exact ⟨hx,hx,.nil,Walk.IsPath.nil,by simpa using hx'⟩
    · obtain ⟨hr,hz',p,_,hp⟩ := ih z hz
      let q : (G.induce (V : Set (Fin m))).Walk ⟨r,hr⟩ ⟨x,hx⟩ := p.concat hzx
      change (G.induce (V : Set (Fin m))).Adj ⟨z,hz'⟩ ⟨x,hx⟩ at hzx
      refine ⟨hr,hx,q.toPath.val,q.toPath.property,?_⟩
      intro y hy
      have hq := q.support_toPath_subset_support hy
      unfold q at hq; rw [Walk.support_concat,List.mem_append,List.mem_singleton] at hq
      rcases hq with h|rfl
      · exact hp _ h
      exact hx'

lemma flood_of' {a b : (V : Set (Fin m))} (p : (G.induce (V : Set (Fin m))).Walk a b)
    (h : ∀ y ∈ p.support, y.val ∈ H) {k : ℕ} (hk : p.length<k) :
    b.val ∈ (expand G V H a.val)^[k] ∅ := by
  induction p using Walk.concatRec generalizing k with
  | @Hnil a =>
    cases k with
    | zero => omega
    | succ k => rw [Function.iterate_succ_apply'];exact Finset.mem_filter.mpr ⟨a.property,h _ (by simp),Or.inl rfl⟩
  | @Hconcat a b c p hbc ih =>
    rw [Walk.length_concat] at hk
    cases k with
    | zero => omega
    | succ k =>
      rw [Function.iterate_succ_apply']
      refine Finset.mem_filter.mpr ⟨c.property,h _ ((p.concat hbc).end_mem_support),
        Or.inr ⟨b.val,ih ?_ (by omega),hbc⟩⟩
      intro y hy
      exact h _ (by rw [Walk.support_concat];exact List.mem_append_left _ hy)

lemma flood_of {a b : (V : Set (Fin m))} (p : (G.induce (V : Set (Fin m))).Walk a b)
    (hp : p.IsPath) (h : ∀ y ∈ p.support, y.val ∈ H) : b.val ∈ flood G V H a.val := by
  apply flood_of' _ _ _ p h
  have hm := hp.length_lt
  refine hm.trans_le ?_
  conv_rhs => rw [←Fintype.card_fin m]
  exact Fintype.card_le_of_injective _ Subtype.val_injective

lemma descendants_eq (ha : G.IsAcyclic) (v : Fin m) :
    descendants G V r v=flood G V V r \ flood G V (V.erase v) r := by
  ext x
  rw [Finset.mem_sdiff]
  constructor
  · intro hx
    obtain ⟨_,hr,hx,p,hp,hv⟩ := Finset.mem_filter.mp hx
    refine ⟨flood_of _ _ _ p hp (fun y _ => y.property),?_⟩
    intro h
    obtain ⟨_,_,q,hq,hq'⟩ := flood_to (k:=m) G V (V.erase v) r x h
    have he : p=q := congrArg Subtype.val (((ha.induce _).subsingleton_path _ _).elim ⟨p,hp⟩ ⟨q,hq⟩)
    rw [he] at hv
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hv
    exact (Finset.mem_erase.mp (hq' y hy)).1 rfl
  · rintro ⟨h,h'⟩
    obtain ⟨hr,hx,p,hp,hp'⟩ := flood_to (k:=m) G V V r x h
    refine Finset.mem_filter.mpr ⟨hx,hr,hx,p,hp,?_⟩
    by_contra hh
    apply h' (flood_of _ _ _ p hp _)
    intro y hy
    exact Finset.mem_erase.mpr ⟨fun he => hh (List.mem_map.mpr ⟨y,hy,he⟩),y.property⟩
end Flood


section Source
variable {ι κ : Type} {D : Src ι} {E : Src κ} {z : κ → ι} {m n : ι → ℕ}
abbrev extR (D : Src ι) (m : ι → ℕ) := extend D (fun i => Bundle (m i)) encBits (fun _ => row)
abbrev extF (D : Src ι) (m : ι → ℕ) := index D m
lemma rLast (D : Src ι) (m : ι → ℕ) : R (extR D m) (fun i => i.2) := last _ _ _ _

def Graph (D : Src ι) (G : ∀ i,SimpleGraph (Fin (m i))) :=
  ∀ ⦃κ : Type⦄ ⦃E : Src κ⦄ (z : κ → ι), C E D.e (fun k => D.x (z k)) →
    ∀ (v w : ∀ k, Fin (m (z k))), F E v → F E w → T E (fun k => (G (z k)).Adj (v k) (w k))
def Pred (D : Src ι) (p : ∀ i,Bundle (m i) → Prop) :=
  ∀ ⦃κ : Type⦄ ⦃E : Src κ⦄ (z : κ → ι), C E D.e (fun k => D.x (z k)) →
    ∀ (V : ∀ k, Bundle (m (z k))), R E V → T E (fun k => p (z k) (V k))
variable {G : ∀ i, SimpleGraph (Fin (m i))} {V H : ∀ i,Bundle (m i)}
    {r v : ∀ i,Fin (m i)} {p : ∀ i,Bundle (m i) → Prop}

lemma Graph.pull (h : Graph D G) (hz : C E D.e (fun k => D.x (z k))) :
    Graph E (fun k => G (z k)) :=
  fun ⦃_ _⦄ y hy => h (z ∘ y) (hz.pull hy)
lemma Pred.pull (h : Pred D p) (hz : C E D.e (fun k => D.x (z k))) :
    Pred E (fun k => p (z k)) :=
  fun ⦃_ _⦄ y hy => h (z ∘ y) (hz.pull hy)

lemma Graph.expand (h : Graph D G) (hm : U D m) (hV : R D V) (hH : R D H) (hr : F D r)
    {S : ∀ i,Bundle (m i)} (hs : R D S) :
    R D (fun i => TrPT.expand (G i) (V i) (H i) (r i) (S i)) := by
  apply hm.introR
  let X := index D m
  let Y := index X (fun i => m i.1)
  have hx := index_last D m
  have hy := index_last X (fun i => m i.1)
  have hyx := h (E:=Y) (fun j => j.1.1) (C.id D).up.up (fun j => j.2) (fun j => j.1.2) hy hx.up
  have he := C.some (m:=fun i : (Σ i,Fin (m i)) => m i.1) (D:=X)
    (a:=fun i y => y ∈ S i.1 ∧ (G i.1).Adj y i.2) hm.up ((hy.mem hs.up.up).and hyx)
  apply ((hx.mem hV.up).and ((hx.mem hH.up).and ((hx.fe hr.up).or he))).congr
  intro i;apply Bool.eq_iff_iff.mpr;simp [TrPT.expand]

lemma Graph.flood (h : Graph D G) (hm : U D m) (hV : R D V) (hH : R D H) (hr : F D r) :
    R D (fun i => TrPT.flood (G i) (V i) (H i) (r i)) := by
  apply hm.repeat (s:=fun i => Bundle (m i)) (r:=fun _ => row)
    (step:=fun i => TrPT.expand (G i) (V i) (H i) (r i)) (z:=fun _ => ∅) hm
    (by intro i a;simp [encBits_apply,row]) hm.empty
  have hz : C (extR D m) D.e (fun j => D.x j.1) := (C.id D).up
  exact Graph.expand (h.pull (z:=Sigma.fst) hz) hm.up hV.up hH.up hr.up (rLast D m)

lemma Graph.desc (h : Graph D G) (ha : ∀ i,(G i).IsAcyclic) (hm : U D m)
    (hV : R D V) (hr : F D r) (hv : F D v) :
    R D (fun i => descendants (G i) (V i) (r i) (v i)) := by
  apply (hm.sdiff (h.flood hm hV hV hr) (h.flood hm hV (hm.erase hV hv) hr)).congr
  intro i;dsimp only;rw [descendants_eq _ _ _ (ha _)]


lemma Graph.cut (h : Graph D G) (ha : ∀ i,(G i).IsAcyclic) (hm : U D m)
    (hV : R D V) (hr : F D r) (hv : F D v) (hp : Pred D p) :
    T D (fun i => Cut (G i) (V i) (p i) (r i) (v i)) := by
  have hd := h.desc ha hm hV hr hv
  have hq := hp id (C.id D) _ hd
  have hw := index_last D m
  have hx : C (index D m) D.e (fun i => D.x i.1) := (C.id D).up
  have hw' := Graph.desc (h.pull (z:=Sigma.fst) hx) (fun i => ha _) hm.up hV.up hr.up hw
  have hchild := (h Sigma.fst hx _ _ hv.up hw).and ((hw.mem hd.up).and (hw.fe hv.up).not)
  have ht := hp Sigma.fst hx _ hw'
  have hh := hm.all (a:=fun i w => Child (G i) (V i) (r i) (v i) w →
      ¬ p i (descendants (G i) (V i) (r i) w)) (hchild.imp ht.not)
  apply ((hr.mem hV).and ((hv.mem hV).and (hq.and hh))).congr
  intro i
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact ⟨fun e => ⟨e.1,e.2.1,e.2.2.1,e.2.2.2⟩,fun e => ⟨e.root,e.pivot,e.ok,e.minimal⟩⟩

variable [∀ i,NeZero (m i)]
lemma Graph.piece (h : Graph D G) (ha : ∀ i,(G i).IsAcyclic) (hm : U D m)
    (hV : R D V) (hp : Pred D p) :
    R D (fun i => TreeGreedy.piece (G i) (V i) (p i)) := by
  have hr : F D (fun i => first (fun x => x ∈ V i)) :=
    hm.first (a:=fun i x => x ∈ V i) ((index_last D m).mem hV.up)
  have hx : C (index D m) D.e (fun i => D.x i.1) := (C.id D).up
  have hh := Graph.cut (h.pull (z:=Sigma.fst) hx) (fun i => ha _) hm.up hV.up hr.up
    (index_last D m) (hp.pull (z:=Sigma.fst) hx)
  exact h.desc ha hm hV hr (hm.first
    (a:=fun i x => Cut (G i) (V i) (p i) (first (fun x => x ∈ V i)) x) hh)

lemma Graph.pack (h : Graph D G) (hg : ∀ i,(G i).IsTree) (hm : U D m)
    (hp : Pred D p) (hmono : ∀ i,Monotone (p i)) (hn : U D n) (hpos : ∀ i,0<n i) :
    T D (fun i => Pack (G i) Finset.univ (n i) (p i)) := by
  let S (i : ι) := (prune (G i) (p i))^[n i-1] Finset.univ
  have hs : R D S := by
    apply (hn.sub (C.const 1)).repeat (s:=fun i => Bundle (m i)) (r:=fun _ => row)
      (step:=fun i => prune (G i) (p i)) (z:=fun _ => Finset.univ) hm
      (by intro i a;simp [encBits_apply,row]) hm.univ
    have hx : C (extR D m) D.e (fun i => D.x i.1) := (C.id D).up
    have hd := Graph.piece (h.pull (z:=Sigma.fst) hx) (fun i => (hg _).2) hm.up (rLast D m)
      (hp.pull (z:=Sigma.fst) hx)
    exact (hp Sigma.fst hx _ (rLast D m)).ifR (C.sdiff hm.up (rLast D m) hd) (C.empty hm.up)
  apply ((hm.nonempty hs).and (hp id (C.id D) _ hs)).congr
  intro i;apply Bool.eq_iff_iff.mpr
  simp only [S,decide_eq_true_eq,id_eq]
  have e := pack_test (k:=n i-1) (hg i).2 (hmono i) (univ_connected _ (hg i).1)
  rw [Nat.sub_add_cancel (hpos _)] at e
  exact e.symm


def Pref (D : Src ι) (u : ∀ i,Fin (n i) → Fin (m i) → ℝ) :=
  ∀ ⦃κ : Type⦄ ⦃E : Src κ⦄ (z : κ → ι), C E D.e (fun k => D.x (z k)) →
    ∀ (a : ∀ k, Fin (n (z k))) (V H : ∀ k, Bundle (m (z k))),
      F E a → R E V → R E H → T E (fun k =>
        value (u (z k) (a k)) (V k) < value (u (z k) (a k)) (H k))

def Wishes (D : Src ι) (P : ∀ i, Fin (n i) → Bundle (m i) → Prop) :=
  ∀ ⦃κ : Type⦄ ⦃E : Src κ⦄ (z : κ → ι), C E D.e (fun k => D.x (z k)) →
    ∀ (a : ∀ k, Fin (n (z k))) (V : ∀ k, Bundle (m (z k))),
      F E a → R E V → T E (fun k => P (z k) (a k) (V k))

lemma Pref.wishes {u : ∀ i,Fin (n i) → Fin (m i) → ℝ} (h : Pref D u)
    (hG : Graph D G) (hg : ∀ i,(G i).IsTree) (hm : U D m) (hn : U D n)
    (hc : ∀ i, IsCFD (u i)) :
    Wishes D (fun i a => Safe (G i) (n i) (u i a)) := by
  intro κ E z hz a V ha hV
  let p (j : κ) := fun W : Bundle (m (z j)) => value (u (z j) (a j)) (V j) < value (u (z j) (a j)) W
  have hP : Pred E p := by
    intro κ' E' z' hz' W hW
    exact h (z ∘ z') (hz.pull hz') _ _ _ (ha.pull hz') (hV.pull hz') hW
  have hmono (j : κ) : Monotone (p j) :=
    fun _ _ h' h₁ => lt_of_lt_of_le h₁ (value_mono _ ((hc _).2.2.1 _) _ _ h')
  exact (Graph.pack (hG.pull hz) (fun j => hg _) (hm.pull hz) hP hmono
    (hn.pull hz) (fun j => (hc _).1)).not

variable {P : ∀ i, Fin (n i) → Bundle (m i) → Prop}
omit [∀ i,NeZero (m i)] in
lemma Wishes.pull (h : Wishes D P) (hz : C E D.e (fun j => D.x (z j))) :
    Wishes E (fun j => P (z j)) :=
  fun ⦃_ _⦄ y hy => h (z ∘ y) (hz.pull hy)

omit [∀ i,NeZero (m i)] in
lemma Wishes.many (h : Wishes D P) (hn : U D n) {A : ∀ i, Bundle (n i)} (ha : R D A) :
    Pred D (fun i => TreeGreedy.many (P i) (A i)) := by
  intro κ E z hz H hH
  have hq := index_last E (fun j => n (z j))
  have hx := h (fun j : (Σ j,Fin (n (z j))) => z j.1) hz.up _ _ hq hH.up
  exact (hn.pull hz).some (a:=fun j a => a ∈ A (z j) ∧ P (z j) a (H j))
    ((hq.mem (ha.pull hz).up).and hx)

abbrev storeE := encPair encBits (encPair encBits (encList encBits))
def store {m n : ℕ} (s : TreeGreedy.State m n) :=
  (row s.1,row s.2.1,List.ofFn fun j => row (s.2.2 j))
lemma row_len {m : ℕ} (V : Bundle m) : (row V).length=m := by simp [row]
lemma store_len {m n : ℕ} (s : TreeGreedy.State m n) :
    (storeE (store s)).length = 2*m+1+(2*n+1+n*(2*m+1)) := by
  simp only [storeE,store,length_encPair,encBits_apply,row_len]
  have h (f : Fin n → Bundle m) :
      (encList encBits (List.ofFn (fun i => row (f i)))).length = n*(2*m+1) := by
    clear s
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.ofFn_succ,encList_cons,List.length_append,length_frame,encBits_apply,row_len,
        ih (fun i : Fin n => f i.succ)];ring
  rw [h]


variable [∀ i,NeZero (n i)]
lemma Wishes.step (h : Wishes D P) (hG : Graph D G) (ha : ∀ i,(G i).IsAcyclic) (hm : U D m) (hn : U D n)
    {s : ∀ i,TreeGreedy.State (m i) (n i)} (hs : C D storeE (fun i => store (s i))) :
    C D storeE (fun i => store (TreeGreedy.step (G i) (P i) (s i))) := by
  have hV : R D (fun i => (s i).1) := hs.map (fst _ _)
  have hA : R D (fun i => (s i).2.1) := (hs.map (snd _ _)).map (fst _ _)
  have hrows : C D (encList encBits) (fun i => List.ofFn fun j => row ((s i).2.2 j)) :=
    (hs.map (snd _ _)).map (snd _ _)
  let B (i : ι) := TreeGreedy.piece (G i) (s i).1 (TreeGreedy.many (P i) (s i).2.1)
  have hB : R D B := hG.piece ha hm hV (h.many hn hA)
  let v (i : ι) := first (fun j => j ∈ (s i).2.1 ∧ P i j (B i))
  have hx := index_last D n
  have hv : F D v := hn.first (a:=fun i j => j ∈ (s i).2.1 ∧ P i j (B i))
    ((hx.mem hA.up).and (h Sigma.fst (C.id D).up _ _ hx hB.up))
  have hrow : R (index D n) (fun j => (s j.1).2.2 j.2) := by
    apply (C.lookup hrows.up hx []).congr
    intro j
    simp [List.getD_eq_getElem?_getD]
  have hrow' : R (index D n) (fun j => Function.update (s j.1).2.2 (v j.1) (B j.1) j.2) := by
    apply ((hx.fe hv.up).ifR hB.up hrow).congr
    intro j
    by_cases h : j.2=v j.1
    · simp [h]
    simp [h]
  exact (hm.sdiff hV hB).pair ((hn.erase hA hv).pair
    (hn.tabs (a:=fun i j => row (Function.update (s i).2.2 (v i) (B i) j)) hrow'))

lemma Wishes.alloc (h : Wishes D P) (hG : Graph D G) (ha : ∀ i,(G i).IsAcyclic) (hm : U D m) (hn : U D n) :
    C D storeE (fun i => store ((TreeGreedy.step (G i) (P i))^[n i] (start (m i) (n i)))) := by
  have hu : U D (fun i => 2*m i+1) := ((C.const 2).mul hm).add (C.const 1)
  have hv := (((C.const 2).mul hn).add (C.const 1)).add (hn.mul hu)
  apply hn.repeat (s:=fun i => TreeGreedy.State (m i) (n i)) (r:=fun _ => store)
    (step:=fun i => TreeGreedy.step (G i) (P i)) (z:=fun i => start (m i) (n i)) (hu.add hv)
    (fun _ _ => (store_len _).le)
  · exact hm.univ.pair (hn.univ.pair
      (hn.tabs (a:=fun i _ => row (∅ : Bundle (m i))) hm.empty.up))
  · let Y := extend D (fun i => TreeGreedy.State (m i) (n i)) storeE (fun _ => store)
    have hx : C Y D.e (fun j => D.x j.1) := (C.id D).up
    exact Wishes.step (h.pull (z:=Sigma.fst) hx) (hG.pull (z:=Sigma.fst) hx)
      (fun j => ha _) hm.up hn.up (s:=Sigma.snd) (last _ _ _ _)

lemma Pref.assign {u : ∀ i,Fin (n i) → Fin (m i) → ℝ} (h : Pref D u)
    (hG : Graph D G) (hg : ∀ i,(G i).IsTree) (hm : U D m) (hn : U D n)
    (hc : ∀ i, IsCFD (u i)) :
    C D (encList encBits) (fun i => List.ofFn fun j => row (TreeGreedy.assign (G i) (u i) j)) := by
  have hs := Wishes.alloc (h.wishes hG hg hm hn hc) hG (fun i => (hg i).2) hm hn
  exact (hs.map (snd _ _)).map (snd _ _)

end Source
end
end TrPT


namespace TrPT
open TreeGreedy FairDivisionGraph.TreeMMS SimpleGraph
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 200000
noncomputable section

local notation "Poly" => ComputableTidilyInPolyTime
local notation "put" => OptimalQueuingComplexity.Restless.encNat
local notation "frac" => OptimalQueuingComplexity.Restless.encRat
local notation "table" => OptimalQueuingComplexity.Restless.encTable


def shift (p : Bits × Bits) :=
  if p.1.headD false == p.1.tail.headD false then (p.1.drop 2,p.1.headD false :: p.2) else p
def scan (x : Bits) := shift^[x.length] (x,[])
def parse (x : Bits) := ofBits (scan x).2.reverse
def afterN (x : Bits) := (scan x).1.drop 2
def numerator (x : Bits) := parse x.tail
def denominator (x : Bits) := parse (afterN x.tail)
def afterQ (x : Bits) := afterN (afterN x.tail)

lemma shift_pt : Poly shift (encPair encBits encBits) (encPair encBits encBits) := by
  have hl := fst encBits encBits
  have hh := listHeadDWithInput false (bitsToList.comp hl)
  have ht := listHeadDWithInput false (bitsToList.comp (bitsTail.comp hl))
  have htest : Poly (fun x : Bits × Bits => x.1.headD false == x.1.tail.headD false)
      (encPair encBits encBits) encBool := by
    have h : Poly (fun p : Bool × Bool => p.1 == p.2) (encPair encBool encBool) encBool := by fun_prop
    exact h.comp (hh.prod ht)
  exact htest.ite' ((bitsDropWithInput hl (const 2)).prod (bitsCons hh (snd _ _))) id'
lemma scan_pt : Poly scan encBits (encPair encBits encBits) := by
  apply iterate_of_bounded_growth (growth:=1) length_bits (id'.prod (const [])) shift_pt
  intro p;unfold shift;split <;> simp [encBits_apply]; omega
lemma parse_pt : Poly parse encBits encNat :=
  bitsToNat.comp (bitsReverse.comp scan_pt.snd')
lemma afterN_pt : Poly afterN encBits encBits :=
  bitsDropWithInput scan_pt.fst' (const 2)
lemma numerator_pt : Poly numerator encBits encNat := parse_pt.comp bitsTail
lemma denominator_pt : Poly denominator encBits encNat := parse_pt.comp (afterN_pt.comp bitsTail)
lemma afterQ_pt : Poly afterQ encBits encBits := afterN_pt.comp (afterN_pt.comp bitsTail)
lemma afterN_len (x : Bits) : (afterN x).length ≤ x.length := by
  have h (n : ℕ) : (shift^[n] (x,[])).1.length ≤ x.length := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      generalize (shift^[n] (x,[])) = a at *; unfold shift; split
      · simp only [List.length_drop];omega
      · exact ih
  unfold afterN scan; rw [List.length_drop];exact (Nat.sub_le _ _).trans (h _)

lemma scan_eq (n : ℕ) (x : Bits) : scan (put n ++ x) = (false :: true :: x,n.bits.reverse) := by
  have h (l a : Bits) (k : ℕ) (hk : l.length ≤ k) :
      shift^[k] (((l.flatMap fun b => [b,b]) ++ false :: true :: x),a) =
        (false :: true :: x,l.reverse ++ a) := by
    induction l generalizing k a with
    | nil =>
      simp only [List.flatMap_nil,List.nil_append,List.reverse_nil]
      apply Function.iterate_fixed
      simp [shift]
    | cons b l ih =>
      cases k with
      | zero => simp at hk
      | succ k =>
        rw [Function.iterate_succ_apply]
        simpa [shift,List.reverse_cons] using ih (b::a) k (by simpa using hk)
  have he (l : Bits) : (l.flatMap fun b => [b,b]).length = 2*l.length := by
    induction l <;> simp_all; omega
  unfold scan OptimalQueuingComplexity.Restless.encNat
  rw [List.append_assoc]
  exact (h _ [] _ (by simp [he];omega)).trans (by simp)
lemma parse_eq (n : ℕ) (x : Bits) : parse (put n ++ x) = n := by
  rw [parse,scan_eq,List.reverse_reverse];exact Nat.foldr_bit_bits n
lemma afterN_eq (n : ℕ) (x : Bits) : afterN (put n ++ x) = x := by rw [afterN,scan_eq];rfl
lemma numerator_eq (q : ℚ) (x : Bits) : numerator (frac q ++ x) = q.num.natAbs := by
  simp [numerator,OptimalQueuingComplexity.Restless.encRat,OptimalQueuingComplexity.Restless.encInt,parse_eq]
lemma denominator_eq (q : ℚ) (x : Bits) : denominator (frac q ++ x) = q.den := by
  simp [denominator,OptimalQueuingComplexity.Restless.encRat,OptimalQueuingComplexity.Restless.encInt,parse_eq,afterN_eq]
lemma afterQ_eq (q : ℚ) (x : Bits) : afterQ (frac q ++ x) = x := by
  simp [afterQ,OptimalQueuingComplexity.Restless.encRat,OptimalQueuingComplexity.Restless.encInt,afterN_eq]


def skip (x : Bits × ℕ) := afterQ^[x.2] x.1
lemma skip_pt : Poly skip (encPair encBits encUnary) encBits := by
  apply iterate_of_bounded_growth (growth:=0) (snd _ _) (fst _ _) afterQ_pt
  intro x;rw [encBits_apply,encBits_apply,Nat.add_zero]
  exact (afterN_len _).trans ((afterN_len _).trans (by simp))

section Tables
variable {m n : ℕ} {α : Type}
lemma table_cons (f : α → Bits) (a : Fin (n+1) → α) :
    table f a=f (a 0) ++ table f (fun i : Fin n => a i.succ) := by
  simp [OptimalQueuingComplexity.Restless.encTable,List.finRange_succ,List.flatMap_map]
lemma table_skip (f : α → Bits) (s : Bits → Bits) (w : ℕ)
    (hs : ∀ a x, s^[w] (f a ++ x)=x) (a : Fin n → α) (x : Bits) :
    s^[n*w] (table f a ++ x) = x := by
  induction n with
  | zero => simp [OptimalQueuingComplexity.Restless.encTable]
  | succ n ih =>
    rw [table_cons,List.append_assoc,Nat.succ_mul,Function.iterate_add_apply,hs,ih]

lemma table_seek (f : α → Bits) (s : Bits → Bits) (w : ℕ)
    (hs : ∀ a x, s^[w] (f a ++ x)=x) (a : Fin n → α) (i : Fin n) (x : Bits) :
    ∃ y, s^[i.val*w] (table f a ++ x) = f (a i) ++ y := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    cases i using Fin.cases with
    | zero => rw [table_cons,List.append_assoc];simp
    | succ i =>
      rw [table_cons,List.append_assoc,Fin.val_succ,Nat.succ_mul,Function.iterate_add_apply,hs]
      exact ih _ i

lemma seek2 (f : α → Bits) (s : Bits → Bits) (hs : ∀ a x, s (f a ++ x) = x)
    (a : Fin n → Fin m → α) (i : Fin n) (j : Fin m) (x : Bits) :
    ∃ y, s^[i.val*m+j.val] (table (table f) a ++ x) = f (a i j) ++ y := by
  have h' : ∀ a x, s^[1] (f a ++ x) = x := hs
  have hr (a : Fin m → α) (x : Bits) : s^[m] (table f a ++ x) = x := by
    simpa only [Nat.mul_one] using table_skip f s 1 h' a x
  obtain ⟨y,hy⟩ := table_seek _ _ _ hr a i x
  rw [add_comm,Function.iterate_add_apply,hy]
  simpa only [Nat.mul_one] using table_seek _ _ _ h' (a i) j y

lemma afterB (a : Fin n → Bool) (x : Bits) :
    List.tail^[n] (table (fun b => [b]) a ++ x)=x := by
  simpa using table_skip (fun b => [b]) List.tail 1 (fun _ _ => rfl) a x
lemma adjLength (a : Fin n → Fin m → Bool) :
    (table (table (fun b => [b])) a).length=n*m := by
  have h (a : Fin m → Bool) : (table (fun b => [b]) a).length=m := by
    simp [OptimalQueuingComplexity.Restless.encTable]
  induction n with
  | zero => simp [OptimalQueuingComplexity.Restless.encTable]
  | succ n ih => rw [table_cons,List.length_append,h,ih,Nat.succ_mul,add_comm]
lemma tail_drop (x : Bits) (n : ℕ) : List.tail^[n] x=x.drop n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply',ih,List.tail_drop]

lemma getB (a : Fin n → Fin m → Bool) (x : Bits) (i : Fin n) (j : Fin m) :
    (table (table (fun b => [b])) a ++ x).getD (i.val*m+j.val) false = a i j := by
  obtain ⟨y,hy⟩ := seek2 (fun b => [b]) List.tail (fun _ _ => rfl) a i j x
  rw [tail_drop] at hy
  rw [List.getD_eq_getElem?_getD,←List.head?_drop,hy];rfl
end Tables


lemma prod_pt : Poly List.prod (encList encNat) encNat := by
  have hq := fst (encPair (encList encNat) encNat) encNat
  have h := foldlWith_of_bounded_growth (encA := encNat) (encL := encList encNat)
    (encB := encNat) (par := fun l : List ℕ => l) (list := fun l => l)
    (step := fun _ s a => s * a) id' id' (const 1) (binary_mul.comp (hq.snd'.prod (snd _ _)))
    (growth := fun l => (encList encNat l).length) (.self)
    (fun l s a ha => by
      have h' := length_le_encList_of_mem encNat ha
      simp only [encNat_apply, Nat.size_eq_bits_len] at h' ⊢
      have := Nat.size_mul_le s a
      omega)
  simpa only [←List.prod_eq_foldl] using h

section Scaling
variable {m : ℕ} (u : Fin m → ℚ)
def weight (j : Fin m) : ℕ :=
  (u j).num.natAbs * ∏ k, if j = k then 1 else (u k).den
def score (B : Bundle m) := ∑ j, if j ∈ B then weight u j else 0

lemma weight_real (hu : ∀ j, 0 ≤ u j) (j : Fin m) :
    (weight u j : ℝ) = (u j : ℝ) * ∏ k, ((u k).den : ℝ) := by
  have hnum : ((u j).num.natAbs : ℝ) = ((u j).num : ℝ) := by
    rw [←Int.cast_natCast,Int.natAbs_of_nonneg (Rat.num_nonneg.mpr (hu j))]
  rw [weight,Nat.cast_mul,hnum,Nat.cast_prod,Rat.cast_def,
    ←Finset.mul_prod_erase Finset.univ (fun k => ((u k).den:ℝ)) (Finset.mem_univ j),
    ←mul_assoc,div_mul_cancel₀ _ (by exact_mod_cast (u j).den_ne_zero)]
  congr 1
  rw [←Finset.mul_prod_erase Finset.univ (fun k => ((if j=k then 1 else (u k).den : ℕ):ℝ))
    (Finset.mem_univ j),if_pos rfl,Nat.cast_one,one_mul]
  refine Finset.prod_congr rfl ?_
  intro k hk
  rw [if_neg (Finset.mem_erase.mp hk).1.symm]

lemma score_real (hu : ∀ j, 0 ≤ u j) (B : Bundle m) :
    (score u B : ℝ) = value (fun j => (u j : ℝ)) B * ∏ k, ((u k).den : ℝ) := by
  rw [score,←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,Nat.cast_sum,value,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => weight_real u hu j
lemma score_lt (hu : ∀ j, 0 ≤ u j) (B H : Bundle m) :
    score u B < score u H ↔ value (fun j => (u j : ℝ)) B < value (fun j => (u j : ℝ)) H := by
  rw [←Nat.cast_lt (α:=ℝ),score_real _ hu,score_real _ hu,mul_lt_mul_iff_left₀]
  exact Finset.prod_pos (fun j _ => by exact_mod_cast (u j).den_pos)
end Scaling

abbrev Good := {I : RationalInput // I.WellFormed ∧ I.graph.IsTree}
def input : Src Good := ⟨Bits,encBits,fun i => encodeInput i.val⟩
def graphData (I : RationalInput) :=
  table (table (fun b => [b])) I.adj ++ table (table frac) I.utility
lemma data_eq (I : RationalInput) : encodeInput I = put I.m ++ (put I.n ++ graphData I) := by
  simp [encodeInput,graphData]
lemma height (i : Good) : i.val.m ≤ (encodeInput i.val).length := by
  rw [data_eq,graphData,List.length_append,List.length_append,List.length_append,adjLength]
  have := Nat.le_mul_of_pos_right i.val.m (i.property.1.1.trans_le i.property.1.2.1)
  omega

lemma m_pt : U input (fun i => i.val.m) := by
  have h := length_bits.prod parse_pt
  refine ⟨_,ComputableInPolyTime.binary_min_unary.tidy.comp h,?_⟩
  intro i
  dsimp only [input,Function.comp_apply]
  have h : parse (encodeInput i.val) = i.val.m := by rw [data_eq,parse_eq]
  rw [h,min_eq_right (height i)]
lemma n_pt : U input (fun i => i.val.n) := by
  have h := length_bits.prod (parse_pt.comp afterN_pt)
  refine ⟨_,ComputableInPolyTime.binary_min_unary.tidy.comp h,?_⟩
  intro i
  dsimp only [input,Function.comp_apply]
  have h : parse (afterN (encodeInput i.val)) = i.val.n := by rw [data_eq,afterN_eq,parse_eq]
  rw [h,min_eq_right (i.property.1.2.1.trans (height i))]
lemma graph_pt : B input (fun i => graphData i.val) :=
  ⟨_,afterN_pt.comp afterN_pt,fun i => by
    dsimp only [input,Function.comp_apply]
    rw [data_eq,afterN_eq,afterN_eq]⟩


lemma utility_pt : B input (fun i => table (table frac) i.val.utility) := by
  have hf : Poly (fun x : Bits × ℕ => x.1.drop x.2) (encPair encBits encUnary) encBits := bitsDropWithInput (fst _ _) (snd _ _)
  apply ((graph_pt.pair (m_pt.mul m_pt)).map hf).congr
  intro i
  exact (show (graphData i.val).drop (i.val.m*i.val.m) = _ by
    unfold graphData
    rw [←adjLength i.val.adj,List.drop_left])

lemma G_pt : Graph input (fun i => i.val.graph) := by
  intro κ E z hz v w hv hw
  have h := (graph_pt.pull hz).bit ((hv.mul (m_pt.pull (z:=z) hz)).add hw)
  apply h.congr
  intro i
  apply Bool.eq_iff_iff.mpr
  dsimp only [graphData]
  simp only [getB,decide_eq_true_eq]
  constructor
  · intro he
    have hh := (z i).property.1
    exact ⟨fun h => by rw [h,hh.2.2.1] at he;contradiction,he,(hh.2.2.2.1 _ _).trans he⟩
  · exact fun h => h.2.1

section Weights
variable {κ : Type} {E : Src κ} {z : κ → Good}
    {a : ∀ i, Fin (z i).val.n} {v : ∀ i, Fin (z i).val.m}

lemma fraction_pt (hz : C E input.e (fun i => input.x (z i))) (ha : F E a) (hv : F E v) :
    C E encNat (fun i => ((z i).val.utility (a i) (v i)).num.natAbs) ∧
    C E encNat (fun i => ((z i).val.utility (a i) (v i)).den) := by
  have h := ((utility_pt.pull (z:=z) hz).pair ((ha.mul (m_pt.pull (z:=z) hz)).add hv)).map skip_pt
  constructor
  · apply (h.map numerator_pt).congr
    intro i
    obtain ⟨y,hy⟩ := seek2 _ _ afterQ_eq (z i).val.utility (a i) (v i) []
    rw [List.append_nil] at hy
    exact (congrArg numerator hy).trans (numerator_eq _ _)
  · apply (h.map denominator_pt).congr
    intro i
    obtain ⟨y,hy⟩ := seek2 _ _ afterQ_eq (z i).val.utility (a i) (v i) []
    rw [List.append_nil] at hy
    exact (congrArg denominator hy).trans (denominator_eq _ _)

lemma weight_pt (hz : C E input.e (fun i => input.x (z i))) (ha : F E a) (hv : F E v) :
    C E encNat (fun i => weight ((z i).val.utility (a i)) (v i)) := by
  have hnum := (fraction_pt (z:=z) hz ha hv).1
  have hk := index_last E (fun i => (z i).val.m)
  have hden := (fraction_pt (κ:=Σ i, Fin (z i).val.m) (E:=index E (fun i => (z i).val.m)) (z:=fun i => z i.1) (a:=fun i => a i.1) (v:=fun i => i.2) hz.up ha.up hk).2
  have hh := (m_pt.pull (z:=z) hz).tabs (a:=fun i j => if v i=j then 1 else ((z i).val.utility (a i) j).den)
    (((hv.up.fe hk).cond (C.const 1) hden).congr (by intro i;by_cases h:v i.1=i.2 <;> simp [h]))
  apply ((hnum.pair (hh.map prod_pt)).map binary_mul).congr
  intro i
  simp only [weight,List.prod_ofFn]

lemma score_pt (hz : C E input.e (fun i => input.x (z i))) (ha : F E a)
    {V : ∀ i, Bundle (z i).val.m} (hV : R E V) :
    C E encNat (fun i => score ((z i).val.utility (a i)) (V i)) := by
  have hk := index_last E (fun i => (z i).val.m)
  have hw := weight_pt (κ:=Σ i, Fin (z i).val.m) (E:=index E (fun i => (z i).val.m)) (z:=fun i => z i.1) (a:=fun i => a i.1) (v:=fun i => i.2) hz.up ha.up hk
  have hh := (m_pt.pull (z:=z) hz).tabs (a:=fun i j => if j ∈ V i then weight ((z i).val.utility (a i)) j else 0)
    (((hk.mem hV.up).cond hw (C.const 0)).congr (by intro i;by_cases h:i.2 ∈ V i.1 <;> simp [h]))
  apply (hh.map binary_sum).congr
  intro i;simp only [score,List.sum_ofFn]

lemma pref_pt : Pref input (fun i => i.val.realUtility) := by
  intro κ E z hz a V H ha hV hH
  apply (((score_pt (z:=z) hz ha hV).pair (score_pt (z:=z) hz ha hH)).map binary_lt).congr
  intro i;apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact score_lt _ ((z i).property.1.2.2.2.2.1 (a i)) _ _
end Weights


lemma read_table (n : ℕ) {α : Type} (e : α → Bits) (r : Bits → Option (α × Bits))
    (hr : ∀ a x, r (e a ++ x)=some (a,x)) (f : Fin n → α) (w : Bits) :
    readTable r n ((List.ofFn (fun i => e (f i))).flatten ++ w) = some (f,w) := by
  induction n with
  | zero =>
    simp only [List.ofFn_zero,List.flatten_nil,List.nil_append,readTable,Option.some.injEq,Prod.mk.injEq]
    exact ⟨funext fun i => i.elim0,trivial⟩
  | succ n ih =>
    rw [List.ofFn_succ,List.flatten_cons,List.append_assoc,readTable,hr]
    simp only [bind,Option.bind]
    rw [ih (fun i => f i.succ)]
    simp only [pure,Option.some.injEq,Prod.mk.injEq]
    exact ⟨funext fun i => by cases i using Fin.cases <;> simp,trivial⟩

lemma flattenS {α : Type} (l : List α) (f : α → Bool) : (l.map (fun i => [f i])).flatten=l.map f := by
  induction l <;>simp_all



lemma output_eq {m n : ℕ} (π : Fin n → Bundle m) :
    decodeAllocation m n (true :: (List.ofFn fun j => row (π j)).flatten) = some π := by
  have h := read_table n (fun f : Fin m → Bool => List.ofFn f) (readTable readBit m)
    (fun f x => by
      simpa [List.ofFn_eq_map,flattenS] using
        read_table m (fun b => [b]) readBit (fun _ _ => rfl) f x)
    (fun i v => decide (v ∈ π i)) []
  rw [List.append_nil] at h
  simp only [decodeAllocation,readBit,bind,Option.bind,Bool.not_true,Bool.false_eq_true,if_false,row,h]
  simp

lemma isCFD (i : Good) : IsCFD i.val.realUtility := by
  obtain ⟨hn,hm,_,_,hu,hv⟩ := i.property.1
  exact ⟨hn,hm,fun a j => by unfold RationalInput.realUtility;exact_mod_cast hu a j,
    fun a => by unfold value RationalInput.realUtility;exact_mod_cast hv a⟩

lemma rational : ∃ f : Bits → Bits, Grunbaum2003.ContainmentPolyTime f ∧ SolvesMMS f := by
  let : ∀ i : Good, NeZero i.val.n := fun i => ⟨ne_of_gt i.property.1.1⟩
  let : ∀ i : Good, NeZero i.val.m := fun i => ⟨ne_of_gt (i.property.1.1.trans_le i.property.1.2.1)⟩
  have hs := Pref.assign pref_pt G_pt (fun i => i.property.2) m_pt n_pt isCFD
  obtain ⟨F,hF,hF'⟩ := hs
  have hbit := bitsCons (const true) (bitsFlatten hF)
  refine ⟨_,HypergraphUnreliability.FPRAS.finite_tm2_of_polyTime (ComputableInPolyTime.of_tidy hbit),?_⟩
  intro I hi hg
  let i : Good := ⟨I,hi,hg⟩
  let : NeZero I.m := ⟨ne_of_gt (hi.1.trans_le hi.2.1)⟩
  let : NeZero I.n := ⟨ne_of_gt hi.1⟩
  refine ⟨TreeGreedy.assign I.graph I.realUtility,?_,TreeGreedy.assign_ok _ _ (isCFD i) hg⟩
  change decodeAllocation I.m I.n (true :: (F (input.x i)).flatten) = _
  rw [hF' i]
  exact output_eq _

end
end TrPT
open FairDivisionGraph.TreeMMS
theorem solution :
    (∀ (m n : ℕ) (G : SimpleGraph (Fin m)) (u : Fin n → Fin m → ℝ),
      IsCFD u → G.IsTree → ∃ π, IsMMS G u π) ∧
    (∃ f : List Bool → List Bool, Grunbaum2003.ContainmentPolyTime f ∧ SolvesMMS f) := by
  refine ⟨?_,TrPT.rational⟩
  intro m n G u hu hg
  let : NeZero n := ⟨ne_of_gt hu.1⟩
  let : NeZero m := ⟨ne_of_gt (hu.1.trans_le hu.2.1)⟩
  exact ⟨_,TreeGreedy.assign_ok _ _ hu hg⟩