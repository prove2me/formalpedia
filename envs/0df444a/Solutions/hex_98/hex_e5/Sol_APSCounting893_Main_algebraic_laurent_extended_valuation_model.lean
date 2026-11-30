-- Prove2me | solution 1 for APSCounting893.Main.algebraic_laurent_extended_valuation_model
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T17:16:54.475023+00:00
-- url     : https://prove2.me/submissions/b6c3384f-0888-4da6-964b-48dfe00be693

import Definitions.hex_46.hex_a9.Def_HahnSeries_RamificationBound
import Theorems.hex_bb.hex_dc.Thm_HahnSeries_isAlgClosed_rat
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma laurent_ram_one_order {K : Type} [Field K] (x : LaurentSeries K) :
    (HahnSeries.puiseuxRamEmb (K:=K) (by decide : 0 < 1) x).orderTop=
      WithTop.map (fun z : ℤ => (z : ℚ)) x.orderTop := by
  change (HahnSeries.embDomain
    ⟨⟨HahnSeries.ramScale 1,HahnSeries.ramScale_injective (by decide : 0 < 1)⟩,
      HahnSeries.ramScale_le_iff (by decide : 0 < 1) _ _⟩ x).orderTop=_
  rw [HahnSeries.orderTop_embDomain]
  apply congrArg (fun f : ℤ → ℚ => WithTop.map f x.orderTop)
  funext z
  change (z : ℚ)/(1 : ℚ)=(z : ℚ)
  exact div_one _
lemma algebraic_laurent_extended_valuation_model_proof (K : Type) [Field K] [IsAlgClosed K] :
    ∃ (ψ : AlgebraicClosure (LaurentSeries K) →+* HahnSeries ℚ K)
      (v : AddValuation (AlgebraicClosure (LaurentSeries K)) (WithTop ℚ)),
      Function.Injective ψ ∧
      (∀ x : LaurentSeries K,
        ψ (algebraMap (LaurentSeries K) (AlgebraicClosure (LaurentSeries K)) x)=
          HahnSeries.puiseuxRamEmb (K:=K) (by decide : 0 < 1) x) ∧
      (∀ z : AlgebraicClosure (LaurentSeries K),v z=(ψ z).orderTop) ∧
      (∀ x : LaurentSeries K,
        v (algebraMap (LaurentSeries K) (AlgebraicClosure (LaurentSeries K)) x)=
          WithTop.map (fun n : ℤ => (n : ℚ)) x.orderTop) := by
  let ι : LaurentSeries K →+* HahnSeries ℚ K :=
    HahnSeries.puiseuxRamEmb (K:=K) (by decide : 0 < 1)
  letI : Algebra (LaurentSeries K) (HahnSeries ℚ K) := ι.toAlgebra
  letI : IsAlgClosed (HahnSeries ℚ K) := HahnSeries.isAlgClosed_rat
  let φ : AlgebraicClosure (LaurentSeries K) →ₐ[LaurentSeries K] HahnSeries ℚ K := IsAlgClosed.lift
  let ψ := φ.toRingHom
  let v := AddValuation.comap ψ (HahnSeries.addVal ℚ K)
  have hBase (x : LaurentSeries K) :
      ψ (algebraMap (LaurentSeries K) (AlgebraicClosure (LaurentSeries K)) x)=ι x :=
    φ.commutes x
  refine ⟨ψ,v,ψ.injective,hBase,fun _ => rfl,?_⟩
  intro x
  change (ψ (algebraMap (LaurentSeries K) (AlgebraicClosure (LaurentSeries K)) x)).orderTop=_
  rw [hBase]
  exact laurent_ram_one_order x
end APSCounting893.Main
end Component_0

open APSCounting893.Main
theorem solution (K : Type) [Field K] [IsAlgClosed K] :
    ∃ (ψ : AlgebraicClosure (LaurentSeries K) →+* HahnSeries ℚ K)
      (v : AddValuation (AlgebraicClosure (LaurentSeries K)) (WithTop ℚ)),
      Function.Injective ψ ∧
      (∀ x : LaurentSeries K,
        ψ (algebraMap (LaurentSeries K) (AlgebraicClosure (LaurentSeries K)) x)=
          HahnSeries.puiseuxRamEmb (K:=K) (by decide : 0 < 1) x) ∧
      (∀ z : AlgebraicClosure (LaurentSeries K),v z=(ψ z).orderTop) ∧
      (∀ x : LaurentSeries K,
        v (algebraMap (LaurentSeries K) (AlgebraicClosure (LaurentSeries K)) x)=
          WithTop.map (fun n : ℤ => (n : ℚ)) x.orderTop) := by
  exact APSCounting893.Main.algebraic_laurent_extended_valuation_model_proof K
