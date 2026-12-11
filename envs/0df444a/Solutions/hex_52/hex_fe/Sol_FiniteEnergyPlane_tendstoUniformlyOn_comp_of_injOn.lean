-- Prove2me | solution 1 for FiniteEnergyPlane.tendstoUniformlyOn_comp_of_injOn
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T03:12:16.500163+00:00
-- url     : https://prove2.me/submissions/d1fc9de1-b175-47de-b211-7e96d635727b

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting
open FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Uniform convergence through an injective map on a compact set. Let `e` be continuous and injective on a
compact set `K` of a metric space and `E` continuous on `K`. If maps `a i, b` take values in `K` on `S` and
`e ∘ a i → e ∘ b` uniformly on `S`, then `E ∘ a i → E ∘ b` uniformly on `S`. -/
theorem solution {α β γ ι X : Type*} [MetricSpace α] [MetricSpace β]
    [MetricSpace γ] {e : α → β} {E : α → γ} {K : Set α} (hK : IsCompact K)
    (he : ContinuousOn e K) (hinj : InjOn e K) (hE : ContinuousOn E K)
    {S : Set X} {l : Filter ι} {a : ι → X → α} {b : X → α}
    (ha : ∀ i, ∀ x ∈ S, a i x ∈ K) (hb : ∀ x ∈ S, b x ∈ K)
    (hconv : TendstoUniformlyOn (fun i x => e (a i x)) (fun x => e (b x)) l S) :
    TendstoUniformlyOn (fun i x => E (a i x)) (fun x => E (b x)) l S := by
  rw [Metric.tendstoUniformlyOn_iff] at hconv ⊢
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have : CompactSpace (e '' K) := isCompact_iff_compactSpace.mp (hK.image_of_continuousOn he)
  let g : K → e '' K := fun p => ⟨e p, mem_image_of_mem e p.2⟩
  have hginj : Function.Injective g := fun p q hpq =>
    Subtype.ext (hinj p.2 q.2 (congrArg Subtype.val hpq))
  have hgsurj : Function.Surjective g := by
    rintro ⟨y, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  have hgc : Continuous (Equiv.ofBijective g ⟨hginj, hgsurj⟩) :=
    (he.domRestrict).subtype_mk _
  let φ := hgc.homeoOfEquivCompactToT2
  let F : e '' K → γ := fun y => E (φ.symm y)
  have hFc : Continuous F := (hE.domRestrict).comp φ.symm.continuous
  have hFu := CompactSpace.uniformContinuous_of_continuous hFc
  rw [Metric.uniformContinuous_iff] at hFu
  have key : ∀ p (hp : p ∈ K), F ⟨e p, mem_image_of_mem e hp⟩ = E p := by
    intro p hp
    have : φ.symm ⟨e p, mem_image_of_mem e hp⟩ = ⟨p, hp⟩ := by
      rw [Homeomorph.symm_apply_eq]; rfl
    simp only [F, this]
  intro ε hε
  obtain ⟨δ, hδ, hF⟩ := hFu ε hε
  filter_upwards [hconv δ hδ] with i hi x hx
  have := @hF ⟨e (b x), mem_image_of_mem e (hb x hx)⟩ ⟨e (a i x), mem_image_of_mem e (ha i x hx)⟩
    (by exact hi x hx)
  rw [key _ (hb x hx), key _ (ha i x hx)] at this
  exact this


