-- Prove2me | solution 1 for UpperTheory.Reformulated.B.trace_eq_twisted_trace_of_fixed.trc_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:33:24.8159+00:00
-- url     : https://prove2.me/submissions/17d5abd7-4da2-4b5b-b065-36a24a52690f

import Mathlib
import Definitions.hex_70.hex_fa.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CharacterEigenspaceAddMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open scoped Classical
private theorem UpperTheory.Reformulated.B.trace_eq_twisted_trace_of_fixed.mem_fixed {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (H : Subgroup G) (v : V) :
    v ∈ UpperTheory.Reformulated.B.trace_eq_twisted_trace_of_fixed.fixed ρ H ↔ ∀ a ∈ H, ρ a v = v := by
  constructor
  · intro hv a ha
    simpa using hv ⟨a, ha⟩
  · intro hv a
    simpa using hv a a.2
private theorem UpperTheory.Reformulated.B.trace_eq_twisted_trace_of_fixed.supp_finite {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (H : Subgroup G) (hH : IsOpen (H : Set G)) {C : Set G} (hC : IsCompact C)
    (f : G → ℂ) (hf : ∀ y, f y ≠ 0 → y ∈ C) :
    (Function.support fun q : G ⧸ H ↦ f (Quotient.out q)).Finite := by
  haveI : DiscreteTopology (G ⧸ H) := QuotientGroup.discreteTopology hH
  refine (hC.image (QuotientGroup.continuous_mk (N := H))).finite_of_discrete.subset ?_
  intro q hq
  exact ⟨_, hf _ hq, QuotientGroup.out_eq' q⟩
private theorem UpperTheory.Reformulated.B.trace_eq_twisted_trace_of_fixed.relIndex_ne {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (K I : Subgroup G) (hK : IsCompact (K : Set G))
    (hI : IsOpen (I : Set G)) : I.relIndex K ≠ 0 := by
  haveI : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have h : IsOpen ((I.subgroupOf K : Subgroup K) : Set K) := hI.preimage continuous_subtype_val
  haveI := Subgroup.quotient_finite_of_isOpen _ h
  exact Subgroup.index_ne_zero_of_finite
private theorem UpperTheory.Reformulated.B.trace_eq_twisted_trace_of_fixed.out_mk {G M : Type} [Group G] (H : Subgroup G) (F : G → M)
    (hF : ∀ a ∈ H, ∀ y, F (y * a) = F y) (g : G) :
    F (Quotient.out (QuotientGroup.mk g : G ⧸ H)) = F g := by
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul H g
  rw [hh, hF _ h.2]
private theorem UpperTheory.Reformulated.B.trace_eq_twisted_trace_of_fixed.finsum_le {G M : Type} [Group G] [AddCommMonoid M] {I J : Subgroup G}
    (hIJ : I ≤ J) (hne : I.relIndex J ≠ 0) (F : G → M) (hF : ∀ a ∈ J, ∀ y, F (y * a) = F y)
    (hs : (Function.support fun q : G ⧸ J ↦ F (Quotient.out q)).Finite) :
    ∑ᶠ q : G ⧸ I, F (Quotient.out q) = I.relIndex J • ∑ᶠ q : G ⧸ J, F (Quotient.out q) := by
  haveI : Finite (J ⧸ I.subgroupOf J) := Nat.finite_of_card_ne_zero hne
  haveI := Fintype.ofFinite (J ⧸ I.subgroupOf J)
  have key : ∀ q : G ⧸ I, F (Quotient.out q) =
      F (Quotient.out (Subgroup.quotientEquivProdOfLE hIJ q).1) := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H g =>
      rw [UpperTheory.Reformulated.B.trace_eq_twisted_trace_of_fixed.out_mk I F (fun a ha ↦ hF a (hIJ ha))]
      exact (UpperTheory.Reformulated.B.trace_eq_twisted_trace_of_fixed.out_mk J F hF g).symm
  rw [finsum_congr key, finsum_comp_equiv (Subgroup.quotientEquivProdOfLE hIJ)
    (f := fun p ↦ F (Quotient.out p.1)), finsum_curry _
      ((hs.prod Set.finite_univ).subset (fun p hp ↦ ⟨hp, trivial⟩)), smul_finsum' _ hs]
  refine finsum_congr fun q ↦ ?_
  rw [finsum_eq_sum_of_fintype]
  simp [Subgroup.relIndex, Subgroup.index, Nat.card_eq_fintype_card]
private theorem UpperTheory.Reformulated.B.trace_eq_twisted_trace_of_fixed.term_inv {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (H : Subgroup G) (f : G → ℂ) (hf : ∀ a ∈ H, ∀ y, f (y * a) = f y)
    {v : V} (hv : v ∈ UpperTheory.Reformulated.B.trace_eq_twisted_trace_of_fixed.fixed ρ H) :
    ∀ a ∈ H, ∀ y, f (y * a) • ρ (y * a) v = f y • ρ y v := by
  intro a ha y
  rw [hf a ha, map_mul, Module.End.mul_apply, (UpperTheory.Reformulated.B.trace_eq_twisted_trace_of_fixed.mem_fixed ρ H v).1 hv a ha]
private theorem UpperTheory.Reformulated.B.trace_eq_twisted_trace_of_fixed.levOp_apply {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (K H : Subgroup G) (f : G → ℂ)
    (hs : (Function.support fun q : G ⧸ H ↦ f (Quotient.out q)).Finite) (v : V) :
    UpperTheory.Reformulated.B.trace_eq_twisted_trace_of_fixed.levOp ρ K H f LinearMap.id v =
      (H.relIndex K : ℂ)⁻¹ • ∑ᶠ q : G ⧸ H, f (Quotient.out q) • ρ (Quotient.out q) v := by
  unfold UpperTheory.Reformulated.B.trace_eq_twisted_trace_of_fixed.levOp
  rw [LinearMap.smul_apply]
  congr 1
  exact (LinearMap.applyₗ (R := ℂ) (M₂ := V) v).toAddMonoidHom.map_finsum
    (hs.subset fun q hq h0 ↦ hq (by simp only [show f (Quotient.out q) = 0 from h0, zero_smul]))
private theorem UpperTheory.Reformulated.B.trace_eq_twisted_trace_of_fixed.levOp_mem {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (K H J : Subgroup G) (f : G → ℂ)
    (hs : (Function.support fun q : G ⧸ H ↦ f (Quotient.out q)).Finite)
    (hr : ∀ a ∈ H, ∀ y, f (y * a) = f y) (hl : ∀ a ∈ J, ∀ y, f (a * y) = f y) :
    ∀ v ∈ UpperTheory.Reformulated.B.trace_eq_twisted_trace_of_fixed.fixed ρ H,
      UpperTheory.Reformulated.B.trace_eq_twisted_trace_of_fixed.levOp ρ K H f LinearMap.id v ∈ UpperTheory.Reformulated.B.trace_eq_twisted_trace_of_fixed.fixed ρ J := by
  intro v hv
  rw [UpperTheory.Reformulated.B.trace_eq_twisted_trace_of_fixed.levOp_apply ρ K H f hs]
  refine Submodule.smul_mem _ _ ((UpperTheory.Reformulated.B.trace_eq_twisted_trace_of_fixed.mem_fixed ρ J _).2 fun a ha ↦ ?_)
  have h1 := (ρ a).toAddMonoidHom.map_finsum
    (f := fun q : G ⧸ H ↦ f (Quotient.out q) • ρ (Quotient.out q) v)
    (hs.subset (Function.support_smul_subset_left _ _))
  refine h1.trans ?_
  rw [← finsum_comp_equiv (MulAction.toPerm a : Equiv.Perm (G ⧸ H))
    (f := fun q : G ⧸ H ↦ f (Quotient.out q) • ρ (Quotient.out q) v)]
  refine finsum_congr fun q ↦ ?_
  rw [MulAction.toPerm_apply, ← MulAction.Quotient.mk_smul_out,
    UpperTheory.Reformulated.B.trace_eq_twisted_trace_of_fixed.out_mk H (fun g ↦ f g • ρ g v) (UpperTheory.Reformulated.B.trace_eq_twisted_trace_of_fixed.term_inv ρ H f hr hv)]
  simp [hl a ha]
private theorem UpperTheory.Reformulated.B.trace_eq_twisted_trace_of_fixed.trace_le {V : Type} [AddCommGroup V] [Module ℂ V]
    {P Q : Submodule ℂ V} [FiniteDimensional ℂ Q] (hle : P ≤ Q) (T : V →ₗ[ℂ] V)
    (h : ∀ v ∈ Q, T v ∈ P) :
    LinearMap.trace ℂ P (T.restrict fun v hv ↦ h v (hle hv)) =
      LinearMap.trace ℂ Q (T.restrict fun v hv ↦ hle (h v hv)) := by
  haveI : FiniteDimensional ℂ P := Submodule.finiteDimensional_of_le hle
  exact LinearMap.trace_comp_comm' (Submodule.inclusion hle) (T.restrict h)
end

set_option autoImplicit false
open scoped Classical
namespace UpperTheory.Reformulated.B.trace_eq_twisted_trace_of_fixed
theorem _root_.solution :
    ∀ {G V : Type} [inst : Group G] [inst_1 : TopologicalSpace G] [IsTopologicalGroup G] [inst_3 : AddCommGroup V]
      [inst_4 : _root_.Module ℂ V] (ρ : Representation ℂ G V) (K I : Subgroup G),
      IsOpen (↑K : Set G) →
        IsCompact (↑K : Set G) →
          IsOpen (↑I : Set G) →
            IsCompact (↑I : Set G) →
              I ≤ K →
                ∀ (x : G) (f : G → ℂ),
                  (∀ (y : G), f y = if ∃ a ∈ I, ∃ b ∈ I, y = a * x * b then (1 : ℂ) else (0 : ℂ)) →
                    FiniteDimensional ℂ ↥(UpperTheory.Reformulated.B.trace_eq_twisted_trace_of_fixed.fixed ρ I) →
                      UpperTheory.Reformulated.B.trace_eq_twisted_trace_of_fixed.trc ρ K f = UpperTheory.Reformulated.B.trace_eq_twisted_trace_of_fixed.twTr ρ K I f LinearMap.id := by
  intro G V _ _ _ _ _ ρ K I hKo hKc hIo hIc hIK x f hf hfd
  have hr : ∀ a ∈ I, ∀ y, f (y * a) = f y := by
    intro a ha y
    rw [hf, hf]
    refine if_congr ⟨?_, ?_⟩ rfl rfl
    · rintro ⟨c, hc, b, hb, h⟩
      exact ⟨c, hc, b * a⁻¹, I.mul_mem hb (I.inv_mem ha), by rw [← mul_assoc, ← h, mul_inv_cancel_right]⟩
    · rintro ⟨c, hc, b, hb, h⟩
      exact ⟨c, hc, b * a, I.mul_mem hb ha, by rw [← mul_assoc, ← h]⟩
  have hl : ∀ a ∈ I, ∀ y, f (a * y) = f y := by
    intro a ha y
    rw [hf, hf]
    refine if_congr ⟨?_, ?_⟩ rfl rfl
    · rintro ⟨c, hc, b, hb, h⟩
      refine ⟨a⁻¹ * c, I.mul_mem (I.inv_mem ha) hc, b, hb, ?_⟩
      rw [mul_assoc a⁻¹, mul_assoc a⁻¹, ← h, inv_mul_cancel_left]
    · rintro ⟨c, hc, b, hb, h⟩
      refine ⟨a * c, I.mul_mem ha hc, b, hb, ?_⟩
      rw [h, mul_assoc a, mul_assoc a]
  have hC : IsCompact ((fun p : G × G ↦ p.1 * x * p.2) '' ((I : Set G) ×ˢ (I : Set G))) :=
    (hIc.prod hIc).image (by fun_prop)
  have hsupp : ∀ y, f y ≠ 0 → y ∈ ((fun p : G × G ↦ p.1 * x * p.2) '' ((I : Set G) ×ˢ (I : Set G))) := by
    intro y hy
    rw [hf] at hy
    split_ifs at hy with h
    · obtain ⟨a, ha, b, hb, h⟩ := h
      exact ⟨(a, b), ⟨ha, hb⟩, h.symm⟩
    · exact absurd rfl hy
  unfold UpperTheory.Reformulated.B.trace_eq_twisted_trace_of_fixed.trc
  set J : Subgroup G := K ⊓ UpperTheory.Reformulated.B.trace_eq_twisted_trace_of_fixed.rStab f ⊓ UpperTheory.Reformulated.B.trace_eq_twisted_trace_of_fixed.rStab fun (y : G) ↦ f y⁻¹ with hJ
  have hIJ : I ≤ J := by
    intro a ha
    refine ⟨⟨hIK ha, fun y ↦ hr a ha y⟩, fun y ↦ ?_⟩
    show f (y * a)⁻¹ = f y⁻¹
    rw [mul_inv_rev, hl _ (I.inv_mem ha)]
  have hJK : J ≤ K := fun a ha ↦ ha.1.1
  have hJr : ∀ a ∈ J, ∀ y, f (y * a) = f y := fun a ha y ↦ ha.1.2 y
  have hJl : ∀ a ∈ J, ∀ y, f (a * y) = f y := by
    intro a ha y
    have h : f (y⁻¹ * a⁻¹)⁻¹ = f y⁻¹⁻¹ := (J.inv_mem ha).2 y⁻¹
    simpa using h
  have hJo : IsOpen (J : Set G) := Subgroup.isOpen_mono hIJ hIo
  have hsI := UpperTheory.Reformulated.B.trace_eq_twisted_trace_of_fixed.supp_finite I hIo hC f hsupp
  have hsJ := UpperTheory.Reformulated.B.trace_eq_twisted_trace_of_fixed.supp_finite J hJo hC f hsupp
  have hne : I.relIndex K ≠ 0 := UpperTheory.Reformulated.B.trace_eq_twisted_trace_of_fixed.relIndex_ne K I hKc hIo
  have hmul : I.relIndex J * J.relIndex K = I.relIndex K := Subgroup.relIndex_mul_relIndex I J K hIJ hJK
  have hne1 : I.relIndex J ≠ 0 := left_ne_zero_of_mul (hmul ▸ hne)
  have hle : UpperTheory.Reformulated.B.trace_eq_twisted_trace_of_fixed.fixed ρ J ≤ UpperTheory.Reformulated.B.trace_eq_twisted_trace_of_fixed.fixed ρ I := by
    intro v hv
    rw [UpperTheory.Reformulated.B.trace_eq_twisted_trace_of_fixed.mem_fixed] at hv ⊢
    exact fun a ha ↦ hv a (hIJ ha)
  have h1 : ∀ v ∈ UpperTheory.Reformulated.B.trace_eq_twisted_trace_of_fixed.fixed ρ I,
      UpperTheory.Reformulated.B.trace_eq_twisted_trace_of_fixed.levOp ρ K I f LinearMap.id v ∈ UpperTheory.Reformulated.B.trace_eq_twisted_trace_of_fixed.fixed ρ J :=
    UpperTheory.Reformulated.B.trace_eq_twisted_trace_of_fixed.levOp_mem ρ K I J f hsI hr hJl
  have h2 : ∀ v ∈ UpperTheory.Reformulated.B.trace_eq_twisted_trace_of_fixed.fixed ρ J,
      UpperTheory.Reformulated.B.trace_eq_twisted_trace_of_fixed.levOp ρ K J f LinearMap.id v ∈ UpperTheory.Reformulated.B.trace_eq_twisted_trace_of_fixed.fixed ρ J :=
    UpperTheory.Reformulated.B.trace_eq_twisted_trace_of_fixed.levOp_mem ρ K J J f hsJ hJr hJl
  have h3 : ∀ v ∈ UpperTheory.Reformulated.B.trace_eq_twisted_trace_of_fixed.fixed ρ I,
      UpperTheory.Reformulated.B.trace_eq_twisted_trace_of_fixed.levOp ρ K I f LinearMap.id v ∈ UpperTheory.Reformulated.B.trace_eq_twisted_trace_of_fixed.fixed ρ I :=
    fun v hv ↦ hle (h1 v hv)
  have h4 : ∀ v ∈ UpperTheory.Reformulated.B.trace_eq_twisted_trace_of_fixed.fixed ρ J,
      UpperTheory.Reformulated.B.trace_eq_twisted_trace_of_fixed.levOp ρ K I f LinearMap.id v = UpperTheory.Reformulated.B.trace_eq_twisted_trace_of_fixed.levOp ρ K J f LinearMap.id v := by
    intro v hv
    rw [UpperTheory.Reformulated.B.trace_eq_twisted_trace_of_fixed.levOp_apply ρ K I f hsI, UpperTheory.Reformulated.B.trace_eq_twisted_trace_of_fixed.levOp_apply ρ K J f hsJ,
      UpperTheory.Reformulated.B.trace_eq_twisted_trace_of_fixed.finsum_le hIJ hne1 (fun g ↦ f g • ρ g v)
        (UpperTheory.Reformulated.B.trace_eq_twisted_trace_of_fixed.term_inv ρ J f hJr hv)
        (hsJ.subset (Function.support_smul_subset_left _ _)), ← hmul,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    congr 1
    have : (I.relIndex J : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hne1
    push_cast
    field_simp
  unfold UpperTheory.Reformulated.B.trace_eq_twisted_trace_of_fixed.twTr
  rw [dif_pos h2, dif_pos h3, ← UpperTheory.Reformulated.B.trace_eq_twisted_trace_of_fixed.trace_le hle _ h1]
  congr 1
  ext v
  exact (h4 v v.2).symm
end UpperTheory.Reformulated.B.trace_eq_twisted_trace_of_fixed
