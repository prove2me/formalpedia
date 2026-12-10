-- Prove2me | solution 1 for OneTwoThree.Weighting.deg_one_case
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-10T02:51:29.606409+00:00
-- url     : https://prove2.me/submissions/59b8c63f-c115-4542-a90d-ef06e8a03d4b

import Mathlib
import Definitions.hex_e6.hex_4f.Def_OneTwoThree_Weighting_Setting
import Theorems.hex_37.hex_af.Thm_OneTwoThree_Weighting_lemma_2
import Theorems.hex_7f.hex_d2.Thm_OneTwoThree_Weighting_lemma_7

open Finset SimpleGraph OneTwoThree.Weighting

theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.Connected) (hV : 3 ≤ Fintype.card V)
    (hdeg : ∃ x : V, G.degree x = 1) :
    ∃ ω : Sym2 V → ℕ, IsWeighting G 3 ω ∧ IsVertexColoring G ω := by
  classical
  obtain ⟨x, hx⟩ := hdeg
  rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_one] at hx
  obtain ⟨y, hxN⟩ := hx
  have hxy : G.Adj x y := (G.mem_neighborFinset x y).mp (hxN ▸ Finset.mem_singleton_self y)
  have hyx : y ≠ x := hxy.ne.symm
  let V' : Finset V := ({x} : Finset V)ᶜ
  let G' : SimpleGraph ↥V' := G.induce (V' : Set V)
  have hyV' : y ∈ V' := by simp [V', hyx]
  have hG'_conn : G'.Connected := by
    refine @SimpleGraph.Connected.mk _ G' (fun a b => ?_) ⟨⟨y, hyV'⟩⟩
    suffices hreach : ∀ u : ↥V', G'.Reachable u ⟨y, hyV'⟩ from (hreach a).trans (hreach b).symm
    intro u
    obtain ⟨q⟩ := hG u.1 y
    let p := q.bypass
    have hp := q.bypass_isPath
    refine ⟨p.induce (V' : Set V) fun z hz => ?_⟩
    simp only [Finset.mem_coe, V', Finset.mem_compl, Finset.mem_singleton]
    intro hzx
    obtain ⟨i, hi_eq, hi_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hz
    rw [hzx] at hi_eq
    have hu_ne : u.1 ≠ x := by intro h; have := u.2; simp [V', h] at this
    have hi0 : i ≠ 0 := fun h0 => hu_ne (by rw [← p.getVert_zero, ← h0]; exact hi_eq)
    have hil : i ≠ p.length := fun hl => hyx (by rw [← p.getVert_length, ← hl]; exact hi_eq)
    have hadj1 : p.getVert (i - 1) ∈ G.neighborFinset x := by
      rw [G.mem_neighborFinset]
      have h := p.adj_getVert_succ (by omega : i - 1 < p.length)
      rw [show i - 1 + 1 = i from by omega, hi_eq] at h; exact h.symm
    have hadj2 : p.getVert (i + 1) ∈ G.neighborFinset x := by
      rw [G.mem_neighborFinset]
      have h := p.adj_getVert_succ (by omega : i < p.length); rwa [hi_eq] at h
    rw [hxN, Finset.mem_singleton] at hadj1 hadj2
    have hinj := hp.getVert_injOn (by simp; omega : i - 1 ∈ Set.Iic p.length)
      (by simp; omega : i + 1 ∈ Set.Iic p.length) (hadj1.trans hadj2.symm)
    omega
  obtain ⟨R₀, hR₀_ind, hR₀_conn, _, hyR₀⟩ :=
    OneTwoThree.Weighting.lemma_2 G' hG'_conn (SimpleGraph.Walk.nil (u := (⟨y, hyV'⟩ : ↥V')))
      (by simp) true
  simp only [iff_true] at hyR₀
  by_cases hBeven : Even #R₀ᶜ
  · -- Case 1: |R₀ᶜ| is even -> apply Lemma 7 to G', extend by weight 2 on {x, y}
    have hgood' : IsGoodPartition G' univ R₀ R₀ᶜ := by
      refine ⟨disjoint_compl_right, by ext u; simp, hR₀_ind, ?_, hBeven⟩
      have hiso : G'.between (R₀ : Set ↥V') (R₀ : Set ↥V')ᶜ ≃g
          (G'.between (R₀ : Set ↥V') ((R₀ᶜ : Finset ↥V') : Set ↥V')).induce ((R₀ ∪ R₀ᶜ : Finset ↥V') : Set ↥V') :=
        { toFun := fun u => ⟨u, by simp⟩
          invFun := fun u => u.1
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_rel_iff' := by intro a b; simp [SimpleGraph.between_adj] }
      exact hiso.connected_iff.mp hR₀_conn
    obtain ⟨ω', hω'_bd, hω'_col, hpar'⟩ := OneTwoThree.Weighting.lemma_7 G' hG'_conn R₀ R₀ᶜ hgood'
    let wPair : V → V → ℕ := fun u v =>
      if hu : u ∈ V' then if hv : v ∈ V' then ω' s(⟨u, hu⟩, ⟨v, hv⟩) else 2 else 2
    have hwPair_symm : ∀ u v : V, wPair u v = wPair v u := fun u v => by
      dsimp only [wPair]
      by_cases hu : u ∈ V' <;> by_cases hv : v ∈ V'
      · simp only [hu, hv, ↓reduceDIte]; rw [Sym2.eq_swap]
      · simp [hu, hv]
      · simp [hu, hv]
      · simp [hu, hv]
    let ω : Sym2 V → ℕ := Sym2.lift ⟨wPair, hwPair_symm⟩
    have hω_bd : IsWeighting G 3 ω := by
      intro e he; induction e using Sym2.ind with | _ u v =>
      have hadj : G.Adj u v := G.mem_edgeSet.mp he
      change wPair u v ∈ Finset.Icc 1 3; dsimp only [wPair]
      by_cases hu : u ∈ V' <;> by_cases hv : v ∈ V'
      · simp only [hu, hv, ↓reduceDIte]; exact hω'_bd _ (G'.mem_edgeSet.mpr hadj)
      · simp [hu, hv]
      · simp [hu]
      · simp [hu]
    have hω_x : wdeg G ω x = 2 := by
      unfold wdeg; rw [hxN, Finset.sum_singleton]
      have hx_not : x ∉ V' := by simp [V']
      change wPair x y = 2; simp [wPair, hx_not]
    have hω_y : wdeg G ω y = wdeg G' ω' ⟨y, hyV'⟩ + 2 := by
      have hsplit : G.neighborFinset y =
          ((G.neighborFinset y).filter (· ∈ V')) ∪ {x} := by
        ext w; simp only [Finset.mem_union, Finset.mem_filter, G.mem_neighborFinset, Finset.mem_singleton,
          V', Finset.mem_compl]
        constructor
        · intro hadj; by_cases hwx : w = x
          · exact Or.inr hwx
          · exact Or.inl ⟨hadj, hwx⟩
        · rintro (⟨h, _⟩ | rfl); exacts [h, hxy.symm]
      have hdisj : Disjoint ((G.neighborFinset y).filter (· ∈ V')) {x} :=
        Finset.disjoint_singleton_right.mpr fun hm => by simp [V'] at hm
      have hpart1 : ∑ w ∈ (G.neighborFinset y).filter (· ∈ V'), ω s(y, w) = wdeg G' ω' ⟨y, hyV'⟩ := by
        unfold wdeg
        refine Finset.sum_bij (fun w hw => ⟨w, (Finset.mem_filter.mp hw).2⟩) ?_
          (fun _ _ _ _ h => congr_arg Subtype.val h) ?_ ?_
        · intro w hw; rw [Finset.mem_filter, G.mem_neighborFinset] at hw
          exact (G'.mem_neighborFinset ⟨y, hyV'⟩ ⟨w, hw.2⟩).mpr hw.1
        · intro u hu; rw [G'.mem_neighborFinset] at hu
          exact ⟨u.1, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset y u.1).mpr hu, u.2⟩, rfl⟩
        · intro w hw; change wPair y w = _; simp [wPair, hyV', (Finset.mem_filter.mp hw).2]
      have hpart2 : ω s(y, x) = 2 := by
        have hx_not : x ∉ V' := by simp [V']
        change wPair y x = 2; simp [wPair, hx_not]
      change ∑ w ∈ G.neighborFinset y, ω s(y, w) = _
      rw [hsplit, Finset.sum_union hdisj, hpart1, Finset.sum_singleton, hpart2]
    have hω_other : ∀ (v : V) (hv : v ∈ V'), v ≠ y → wdeg G ω v = wdeg G' ω' ⟨v, hv⟩ := by
      intro v hv hvy
      have hv_notx : ¬ G.Adj v x := fun hadj => by
        have hm : v ∈ G.neighborFinset x := (G.mem_neighborFinset x v).mpr hadj.symm
        rw [hxN, Finset.mem_singleton] at hm; exact hvy hm
      unfold wdeg
      refine Finset.sum_bij (fun w hw => ⟨w, by
        simp only [V', Finset.mem_compl, Finset.mem_singleton]
        intro hwx; exact hv_notx (hwx ▸ (G.mem_neighborFinset v w).mp hw)⟩) ?_
        (fun _ _ _ _ h => congr_arg Subtype.val h) ?_ ?_
      · intro w hw; rw [G.mem_neighborFinset] at hw
        exact (G'.mem_neighborFinset ⟨v, hv⟩ _).mpr hw
      · intro u hu; rw [G'.mem_neighborFinset] at hu
        exact ⟨u.1, (G.mem_neighborFinset v u.1).mpr hu, Subtype.ext rfl⟩
      · intro w hw
        have hwV' : w ∈ V' := by
          simp only [V', Finset.mem_compl, Finset.mem_singleton]
          intro hwx; exact hv_notx (hwx ▸ (G.mem_neighborFinset v w).mp hw)
        change wPair v w = _; simp [wPair, hv, hwV']
    have hy_pos : 1 ≤ wdeg G' ω' ⟨y, hyV'⟩ := by
      have hcardV' : 2 ≤ Fintype.card ↥V' := by
        rw [Fintype.card_coe]; dsimp only [V']
        rw [Finset.card_compl, Finset.card_singleton]; omega
      have : Nontrivial ↥V' := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨z, hz⟩ := exists_ne (⟨y, hyV'⟩ : ↥V')
      obtain ⟨p⟩ := hG'_conn ⟨y, hyV'⟩ z
      cases p with
      | nil => exact absurd rfl hz.symm
      | @cons _ w _ hdw _ =>
        have hmem : w ∈ G'.neighborFinset ⟨y, hyV'⟩ := (G'.mem_neighborFinset _ _).mpr hdw
        have h1 : 1 ≤ ω' s(⟨y, hyV'⟩, w) := (Finset.mem_Icc.mp (hω'_bd _ (G'.mem_edgeSet.mpr hdw))).1
        have hle : ω' s(⟨y, hyV'⟩, w) ≤ wdeg G' ω' ⟨y, hyV'⟩ :=
          Finset.single_le_sum (f := fun u => ω' s(⟨y, hyV'⟩, u)) (fun _ _ => Nat.zero_le _) hmem
        omega
    have hpar : ∀ (v : V) (hv : v ∈ V'), Even (wdeg G ω v) ↔ ⟨v, hv⟩ ∈ R₀ := fun v hv => by
      by_cases hvy : v = y
      · subst hvy; rw [hω_y]; exact ⟨fun _ => hyR₀, fun _ => ((hpar' ⟨v, hv⟩).mpr hyR₀).add ⟨1, rfl⟩⟩
      · rw [hω_other v hv hvy]; exact hpar' ⟨v, hv⟩
    refine ⟨ω, hω_bd, fun u v huv => ?_⟩
    by_cases hux : u = x
    · subst hux
      have hvy : v = y := Finset.mem_singleton.mp (hxN ▸ (G.mem_neighborFinset u v).mpr huv)
      rw [hvy, hω_x, hω_y]; omega
    · by_cases hvx : v = x
      · subst hvx
        have huy : u = y := Finset.mem_singleton.mp (hxN ▸ (G.mem_neighborFinset v u).mpr huv.symm)
        rw [huy, hω_x, hω_y]; omega
      · have huV' : u ∈ V' := by simp [V', hux]
        have hvV' : v ∈ V' := by simp [V', hvx]
        by_cases huR₀ : (⟨u, huV'⟩ : ↥V') ∈ R₀ <;> by_cases hvR₀ : (⟨v, hvV'⟩ : ↥V') ∈ R₀
        · exact absurd huv (hR₀_ind huR₀ hvR₀ fun h => huv.ne (congr_arg Subtype.val h))
        · exact fun h => absurd (h ▸ (hpar u huV').mpr huR₀) ((hpar v hvV').not.mpr hvR₀)
        · exact fun h => absurd (h.symm ▸ (hpar v hvV').mpr hvR₀) ((hpar u huV').not.mpr huR₀)
        · rw [hω_other u huV' (fun h => huR₀ (by subst h; exact hyR₀)),
            hω_other v hvV' (fun h => hvR₀ (by subst h; exact hyR₀))]
          exact hω'_col ⟨u, huV'⟩ ⟨v, hvV'⟩ huv
  · -- Case 2: |R₀ᶜ| is odd -> add x to B, apply Lemma 7 directly to G!
    let R : Finset V := R₀.image Subtype.val
    let B₀ : Finset V := R₀ᶜ.image Subtype.val
    let B : Finset V := insert x B₀
    have hx_notR : x ∉ R := fun hm => by
      obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hm; have := u.2; simp [V', hu] at this
    have hx_notB₀ : x ∉ B₀ := fun hm => by
      obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hm; have := u.2; simp [V', hu] at this
    have hdisj : Disjoint R B := Finset.disjoint_insert_right.mpr ⟨hx_notR,
      Finset.disjoint_left.mpr fun v h1 h2 => by
        obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨u₂, hu₂, heq⟩ := Finset.mem_image.mp h2
        exact (Finset.mem_compl.mp hu₂) (Subtype.ext heq ▸ hu₁)⟩
    have hunion : R ∪ B = univ := by
      ext v; simp only [R, B, B₀, Finset.mem_union, Finset.mem_insert, Finset.mem_image,
        Finset.mem_compl, Finset.mem_univ, iff_true]
      by_cases hvx : v = x
      · exact Or.inr (Or.inl hvx)
      · have hvV' : v ∈ V' := by simp [V', hvx]
        by_cases hvR : (⟨v, hvV'⟩ : ↥V') ∈ R₀
        · exact Or.inl ⟨⟨v, hvV'⟩, hvR, rfl⟩
        · exact Or.inr (Or.inr ⟨⟨v, hvV'⟩, hvR, rfl⟩)
    have hR_ind : G.IsIndepSet (R : Set V) := fun u hu v hv huv => by
      obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
      obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
      exact hR₀_ind hu' hv' fun h => huv (congr_arg Subtype.val h)
    have hBeven' : Even #B := by
      rw [Finset.card_insert_of_notMem hx_notB₀, Finset.card_image_of_injective _ Subtype.val_injective]
      exact (Nat.not_even_iff_odd.mp hBeven).add_one
    have hconn' : ((G.between (R : Set V) (B : Set V)).induce ((R ∪ B : Finset V) : Set V)).Connected := by
      let H := (G.between (R : Set V) (B : Set V)).induce ((R ∪ B : Finset V) : Set V)
      have hy_mem : y ∈ ((R ∪ B : Finset V) : Set V) := by rw [hunion]; simp
      have hyR : y ∈ R := Finset.mem_image.mpr ⟨⟨y, hyV'⟩, hyR₀, rfl⟩
      refine @SimpleGraph.Connected.mk _ H (fun a b => ?_) ⟨⟨y, hy_mem⟩⟩
      suffices hreach : ∀ v : ↥((R ∪ B : Finset V) : Set V), H.Reachable ⟨y, hy_mem⟩ v from
        (hreach a).symm.trans (hreach b)
      intro ⟨v, hv⟩
      by_cases hvx : v = x
      · subst hvx
        exact SimpleGraph.Adj.reachable ⟨hxy.symm, Or.inl ⟨hyR, Finset.mem_insert_self v B₀⟩⟩
      · have hvV' : v ∈ V' := by simp [V', hvx]
        let f : G'.between (R₀ : Set ↥V') (R₀ : Set ↥V')ᶜ →g H :=
          { toFun := fun u => ⟨u.1, by rw [Finset.mem_coe, hunion]; simp⟩
            map_rel' := by
              intro a b hab
              refine ⟨hab.1, ?_⟩
              rcases hab.2 with ⟨haR, hbNR⟩ | ⟨haNR, hbR⟩
              · exact Or.inl ⟨Finset.mem_image.mpr ⟨a, haR, rfl⟩,
                  Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨b, Finset.mem_compl.mpr hbNR, rfl⟩)⟩
              · exact Or.inr ⟨Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a, Finset.mem_compl.mpr haNR, rfl⟩),
                  Finset.mem_image.mpr ⟨b, hbR, rfl⟩⟩ }
        exact (hR₀_conn ⟨y, hyV'⟩ ⟨v, hvV'⟩).map f
    obtain ⟨ω, hω_bd, hω_col, _⟩ :=
      OneTwoThree.Weighting.lemma_7 G hG R B ⟨hdisj, hunion, hR_ind, hconn', hBeven'⟩
    exact ⟨ω, hω_bd, hω_col⟩
