-- Prove2me | solution 1 for WaitFreeTasks.Characterization.original_colors
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:12:05.755681+00:00
-- url     : https://prove2.me/submissions/d5c73e3d-faa2-4da7-b0e6-0db831ba36b8

import Definitions.hex_12.hex_92.Def_WaitFreeTasks_Characterization_Refinement

set_option autoImplicit false
open Classical WaitFreeTasks.Characterization

private theorem scout_face_singleton {V : Type} (v : V) :
    face ({v} : Finset V) = {vpt v} := by
  classical
  ext x
  constructor
  · intro hx
    apply Set.mem_singleton_iff.mpr
    funext w
    by_cases hw : w = v
    · subst w
      simpa [vpt] using hx.2.2
    · have hz := hx.2.1 w (by simpa using hw)
      simpa [vpt, hw] using hz
  · intro hx
    rcases Set.mem_singleton_iff.mp hx with rfl
    refine ⟨?_, ?_, ?_⟩
    · intro w
      by_cases hw : w = v <;> simp [vpt, hw]
    · intro w hw
      have hne : w ≠ v := by simpa using hw
      simp [vpt, hne]
    · simp [vpt]

private theorem scout_carrOf_eq {V : Type} (F : Finset (Finset V))
    (S : Set (V → ℝ)) (τ : Finset V) (hτ : IsCarrierOf F S τ) :
    carrOf F S = τ := by
  classical
  have hex : ∃ ρ, IsCarrierOf F S ρ := ⟨τ, hτ⟩
  rw [carrOf, dif_pos hex]
  apply Finset.Subset.antisymm
  · exact hex.choose_spec.2.2 τ hτ.1 hτ.2.1
  · exact hτ.2.2 _ hex.choose_spec.1 hex.choose_spec.2.1

private theorem scout_vertex_carrier {V : Type} (K : Cx V) (v : V)
    (hv : {v} ∈ K.faces) : carrOf K.faces {vpt v} = {v} := by
  classical
  apply scout_carrOf_eq
  refine ⟨hv, ?_, ?_⟩
  · intro x hx
    simpa only [scout_face_singleton] using hx
  · intro τ hτ hsub
    apply Finset.singleton_subset_iff.mpr
    by_contra hnot
    have hz := (hsub (Set.mem_singleton (vpt v))).2.1 v hnot
    simpa [vpt] using hz

theorem solution {n : ℕ} {VI VO : Type} (hn : 2 ≤ n) (T : Task n VI VO)
    (f : (VI → ℝ) → (VO → ℝ)) (hPL : IsPL T.I.real f)
    (hfin : FiniteToOne T.I.real T.O.real f) (hcar : IsCarried T f)
    (D : GCx (VI → ℝ)) (hD : IsSubdivOf D T.I) (hDf : IsAdapted T f D) :
    ∀ v ∈ verts T.I.faces,
      {vpt v} ∈ D.faces ∧ initColor (by omega) T f (vpt v) = T.idI v := by
  classical
  intro v hv
  obtain ⟨σ, hσ, hvσ⟩ := Finset.mem_biUnion.mp hv
  have hsingle : {v} ∈ T.I.faces :=
    T.I.down_closed σ hσ {v} (Finset.singleton_nonempty v)
      (Finset.singleton_subset_iff.mpr hvσ)
  have hpoint : vpt v ∈ face ({v} : Finset VI) := by
    rw [scout_face_singleton]
    exact Set.mem_singleton _
  constructor
  · have hcover := hpoint
    rw [hD.2 {v} hsingle] at hcover
    obtain ⟨ρ, hcover⟩ := Set.mem_iUnion.mp hcover
    obtain ⟨hρ, hcover⟩ := Set.mem_iUnion.mp hcover
    obtain ⟨hsub, _⟩ := Set.mem_iUnion.mp hcover
    obtain ⟨w, hw⟩ := D.nonempty ρ hρ
    have hwpoint : w ∈ face ({v} : Finset VI) :=
      hsub ((subset_convexHull ℝ (ρ : Set (VI → ℝ))) hw)
    have hweq : w = vpt v := by
      simpa only [scout_face_singleton, Set.mem_singleton_iff] using hwpoint
    apply D.down_closed ρ hρ {vpt v} (Finset.singleton_nonempty _)
    apply Finset.singleton_subset_iff.mpr
    simpa [hweq] using hw
  · have hout := hcar {v} hsingle (vpt v) hpoint
    obtain ⟨τ, hout⟩ := Set.mem_iUnion.mp hout
    obtain ⟨hτ, hfτ⟩ := Set.mem_iUnion.mp hout
    have hτO : τ ∈ T.O.faces := T.sub {v} hsingle hτ
    obtain ⟨w, hw⟩ := T.O.nonempty τ hτO
    have hcolors : ∀ z ∈ τ, T.idO z = T.idI v := by
      intro z hz
      have hmem := T.colors {v} hsingle τ hτ (Finset.mem_image_of_mem T.idO hz)
      simpa only [Finset.image_singleton, Finset.mem_singleton] using hmem
    have hτeq : τ = {w} := by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      refine ⟨hw, ?_⟩
      intro z hz
      exact T.chromO τ hτO hz hw ((hcolors z hz).trans (hcolors w hw).symm)
    have hfw : f (vpt v) = vpt w := by
      simpa only [hτeq, scout_face_singleton, Set.mem_singleton_iff] using hfτ
    have hwO : {w} ∈ T.O.faces := by simpa only [hτeq] using hτO
    unfold initColor
    rw [hfw, scout_vertex_carrier T.O w hwO]
    simpa using hcolors w hw
