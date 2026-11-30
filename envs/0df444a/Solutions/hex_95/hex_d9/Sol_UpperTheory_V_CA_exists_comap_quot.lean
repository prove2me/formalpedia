-- Prove2me | solution 1 for UpperTheory.V.CA.exists_comap_quot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:13:07.373276+00:00
-- url     : https://prove2.me/submissions/758ca0fe-c084-4126-b7c6-4a6f804ea323

import Definitions.hex_7e.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_FinDefs
import Definitions.hex_66.hex_14.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DFactor
import Definitions.hex_dd.hex_d7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DkerOfKills
import Definitions.hex_10.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DToDet
import Definitions.hex_c5.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DGmap
import Definitions.hex_de.hex_db.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DGext
import Definitions.hex_2d.hex_e5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_ExistsOpenNormalSubgroupKillsOfGroupDetLawIsCont
import Definitions.hex_16.hex_dd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_UQuot
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_8a.hex_63.Thm_UpperTheory_V_CA_d_factor
import Theorems.hex_ec.hex_83.Thm_UpperTheory_V_CA_d_ker
import Theorems.hex_14.hex_d0.Thm_UpperTheory_V_CA_d_toDet
import Theorems.hex_2a.hex_de.Thm_UpperTheory_V_W_GDet_ofDet_toDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom



set_option autoImplicit false
open TensorProduct IsLocalRing Polynomial UpperTheory.V.W UpperTheory.V.Alg UpperTheory.V.CA
open UpperTheory UpperTheory.V UpperTheory.V.CA
variable {n : ℕ} {A G : Type} [CommRing A] [Group G]
namespace UpperTheory.V.CA
theorem _root_.solution (D : GDet n A G) (H : Subgroup G) [H.Normal]
    (hD : ∀ h ∈ H, D.Kills (MonoidAlgebra.single h 1 - 1)) :
    ∃ D0 : GDet n A (G ⧸ H), D0.comap (QuotientGroup.mk' H) = D := by
  have hk : ∀ h ∈ H, (MonoidAlgebra.single h 1 - 1 : MonoidAlgebra A G) ∈ D.toDet.ker := fun h hh =>
    (d_ker D.toDet _).1.2 ((d_toDet D _).2.2.2.2 (hD h hh))
  let f : MonoidAlgebra A G →ₐ[A] MonoidAlgebra A (G ⧸ H) := MonoidAlgebra.mapDomainAlgHom A A (QuotientGroup.mk' H)
  let σ : MonoidAlgebra A (G ⧸ H) →+ MonoidAlgebra A G :=
    { toFun := MonoidAlgebra.mapDomain Quotient.out
      map_zero' := MonoidAlgebra.mapDomain_zero _
      map_add' := MonoidAlgebra.mapDomain_add _ }
  have h1 : ∀ y, f (σ y) = y := fun y => by
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | single g r => simp [f, σ]
  have h2 : ∀ x, x - σ (f x) ∈ D.toDet.ker := fun x => by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb =>
      rw [map_add, map_add, add_sub_add_comm]
      exact D.toDet.ker.add_mem ha hb
    | single g r =>
      obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul H g
      have : MonoidAlgebra.single g r - σ (f (MonoidAlgebra.single g r)) =
          - (MonoidAlgebra.single g r * (MonoidAlgebra.single (h : G) 1 - 1)) := by
        simp [f, σ, hh, mul_sub, MonoidAlgebra.single_mul_single]
      rw [this]
      exact D.toDet.ker.neg_mem (D.toDet.ker.mul_mem_left _ _ (hk h h.2))
  obtain ⟨D', hD', -⟩ := d_factor D.toDet f (fun y => ⟨_, h1 y⟩) fun x hx => by
    simpa [hx] using h2 x
  refine ⟨GDet.ofDet D', GDet.ext fun S _ _ x => ?_⟩
  rw [← GDet.ofDet_toDet D, ← hD']
  change D'.D S (toT A _ S (MonoidAlgebra.mapDomainRingHom S (QuotientGroup.mk' H) x)) =
    D'.D S (Algebra.TensorProduct.map (AlgHom.id S S) f (toT A G S x))
  congr 1
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single g r => simp [f, toT_single]
end UpperTheory.V.CA
