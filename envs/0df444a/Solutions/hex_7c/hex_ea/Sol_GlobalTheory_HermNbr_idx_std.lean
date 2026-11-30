-- Prove2me | solution 1 for GlobalTheory.HermNbr.idx_std
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:32:37.222024+00:00
-- url     : https://prove2.me/submissions/ea65ad2f-f4a0-4187-862f-fd93388ff449

import Mathlib
import Definitions.hex_36.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitMulMemIff
import Definitions.hex_ff.hex_73.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StdPowMemOfLe
import Theorems.hex_91.hex_8d.Thm_GlobalTheory_HermNbr_mem_std

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open GlobalTheory GlobalTheory.HermNbr
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K]
  [Algebra O K] [IsFractionRing O K] {r : ℕ}
namespace GlobalTheory.HermNbr
theorem _root_.solution {ϖ : O} (hϖ : Irreducible ϖ) :
    idx ϖ (Submodule.span O (Set.range (Pi.basisFun K (Fin r))) : Submodule O (Fin r → K)) =
      Nat.card (IsLocalRing.ResidueField O) ^ r := by
  classical
  set L0 : Submodule O (Fin r → K) := Submodule.span O (Set.range (Pi.basisFun K (Fin r)))
  have hex : ∀ (x : L0.toAddSubgroup) (i : Fin r), ∃ a : O, algebraMap O K a = (x : Fin r → K) i :=
    fun x i => mem_std.1 x.2 i
  choose a ha using hex
  have hadd : ∀ x y i, a (x + y) i = a x i + a y i := by
    intro x y i
    apply IsFractionRing.injective O K
    rw [map_add, ha, ha, ha]; rfl
  let ψ : L0.toAddSubgroup →+ (Fin r → IsLocalRing.ResidueField O) :=
    AddMonoidHom.mk' (fun x i => IsLocalRing.residue O (a x i)) (by
      intro x y; funext i; simp [hadd])
  have hker : (L0.map (ϖ • (LinearMap.id : (Fin r → K) →ₗ[O] (Fin r → K)))).toAddSubgroup.addSubgroupOf
      L0.toAddSubgroup = ψ.ker := by
    ext x
    rw [AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_ker]
    change (x : Fin r → K) ∈ L0.map _ ↔ (fun i => IsLocalRing.residue O (a x i)) = 0
    rw [funext_iff]
    simp only [Pi.zero_apply, IsLocalRing.residue_eq_zero_iff,
      (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨y, hy, hyx⟩ i
      obtain ⟨b, hb⟩ := mem_std.1 hy i
      refine ⟨b, IsFractionRing.injective O K ?_⟩
      rw [ha, ← hyx, map_mul, hb]
      simp [Algebra.smul_def]
    · intro h
      choose b hb using h
      refine ⟨fun i => algebraMap O K (b i), mem_std.2 fun i => ⟨b i, rfl⟩, ?_⟩
      funext i
      show (ϖ • (fun i => algebraMap O K (b i))) i = (x : Fin r → K) i
      rw [Pi.smul_apply, Algebra.smul_def, ← map_mul, ← hb, ha]
  have hsurj : Function.Surjective ψ := by
    intro z
    choose b hb using fun i => IsLocalRing.residue_surjective (z i)
    have hm : (fun i => algebraMap O K (b i)) ∈ L0.toAddSubgroup := mem_std.2 fun i => ⟨b i, rfl⟩
    refine ⟨⟨_, hm⟩, ?_⟩
    funext i
    change IsLocalRing.residue O (a ⟨_, hm⟩ i) = z i
    have : a ⟨_, hm⟩ i = b i := IsFractionRing.injective O K (by rw [ha])
    rw [this, hb]
  unfold idx
  rw [AddSubgroup.relIndex, hker, AddSubgroup.index_ker, AddMonoidHom.range_eq_top.2 hsurj,
    Nat.card_congr AddSubgroup.topEquiv.toEquiv, Nat.card_fun, Nat.card_eq_fintype_card (α := Fin r),
    Fintype.card_fin]
end GlobalTheory.HermNbr
