-- Prove2me | solution 1 for NUS.MinimalNUS.quotientCoordsQ_collision_rank
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:40:41.719652+00:00
-- url     : https://prove2.me/submissions/0d2ee913-3501-4e83-a78a-30f450ee9540

import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Definitions.hex_d3.hex_9a.Def_NUSLean_FinalDeterminant
import Theorems.hex_62.hex_cc.Thm_NUS_castZQ_injective
import Theorems.hex_31.hex_05.Thm_NUS_MinimalNUS_quotient_collision_rank
import Theorems.hex_ec.hex_2f.Thm_NUS_NearUni_comp


set_option autoImplicit false
open NUS
open Finset Matrix
namespace NUS
namespace MinimalNUS
theorem _root_.solution {p n K : ℕ} (S : MinimalNUS p n)
    (P : S.Pairing) (Q : Submodule ℤ (Fin n → ℤ)) (hQ : Q ≤ S.colLat P)
    (hQr : Module.finrank ℤ Q = n - K)
    (b : Module.Basis (Fin K) ℤ ((Fin n → ℤ) ⧸ Q)) :
    Module.finrank ℚ (Submodule.span ℚ (Set.range fun t =>
      quotientCoordsQ b (Submodule.Quotient.mk (S.rho P t)))) = K - 1 := by
  classical
  let e := b.repr ≪≫ₗ Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin K)
  have hmap : Submodule.map e.toLinearMap (Submodule.span ℤ
      (Set.range fun t => (Submodule.Quotient.mk (S.rho P t) :
        (Fin n → ℤ) ⧸ Q))) =
      Submodule.span ℤ (Set.range fun t =>
        quotientCoordsZ b (Submodule.Quotient.mk (S.rho P t))) := by
    rw [Submodule.map_span]
    congr 1
    ext x
    constructor
    · rintro ⟨y, ⟨t, rfl⟩, rfl⟩
      exact ⟨t, rfl⟩
    · rintro ⟨t, rfl⟩
      exact ⟨Submodule.Quotient.mk (S.rho P t), ⟨t, rfl⟩, rfl⟩
  have he := LinearEquiv.finrank_map_eq e (Submodule.span ℤ
    (Set.range fun t => Submodule.Quotient.mk (S.rho P t)))
  rw [hmap, S.quotient_collision_rank P Q hQ hQr b] at he
  let f := (castZQ (n := K)).domRestrict (Submodule.span ℤ
    (Set.range fun t => quotientCoordsZ b (Submodule.Quotient.mk (S.rho P t))))
  have hf : Function.Injective f := castZQ_injective.comp Subtype.val_injective
  have hfrange : f.range = Submodule.span ℤ (Set.range fun t =>
      quotientCoordsQ b (Submodule.Quotient.mk (S.rho P t))) := by
    rw [LinearMap.range_domRestrict, Submodule.map_span]
    congr 1
    ext x
    constructor
    · rintro ⟨y, ⟨t, rfl⟩, rfl⟩
      exact ⟨t, rfl⟩
    · rintro ⟨t, rfl⟩
      exact ⟨quotientCoordsZ b (Submodule.Quotient.mk (S.rho P t)), ⟨t, rfl⟩, rfl⟩
  have hef := LinearEquiv.finrank_eq (LinearEquiv.ofInjective f hf)
  rw [hfrange] at hef
  letI : Module.Finite ℤ (Submodule.span ℤ (Set.range fun t =>
      quotientCoordsQ b (Submodule.Quotient.mk (S.rho P t)))) :=
    Module.Finite.span_of_finite ℤ (Set.finite_range _)
  calc
    Module.finrank ℚ (Submodule.span ℚ (Set.range fun t =>
        quotientCoordsQ b (Submodule.Quotient.mk (S.rho P t)))) =
      Module.finrank ℤ (Submodule.span ℤ (Set.range fun t =>
        quotientCoordsQ b (Submodule.Quotient.mk (S.rho P t)))) :=
        Submodule.finrank_span_eq_finrank_span ℤ ℚ _
    _ = Module.finrank ℤ (Submodule.span ℤ (Set.range fun t =>
        quotientCoordsZ b (Submodule.Quotient.mk (S.rho P t)))) := hef.symm
    _ = K - 1 := he
end MinimalNUS
end NUS
