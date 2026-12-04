-- Prove2me | solution 1 for GroundTheory.ProfCoh.transportLocal_pi_cup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T11:58:18.851533+00:00
-- url     : https://prove2.me/submissions/f480b0ad-5391-43ab-86dc-403a80ab03f0

import Mathlib
import Definitions.hex_95.hex_c1.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_ConeProduct
import Definitions.hex_c2.hex_3f.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_MackeyCup
import Definitions.hex_55.hex_a2.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseTransport
import Theorems.hex_ec.hex_ac.Thm_GroundTheory_ProfCoh_cochainsMapAlong_cupPairingCochains
import Theorems.hex_fc.hex_f6.Thm_GroundTheory_ProfCoh_transportLocalMor_pairing
import Theorems.hex_ac.hex_43.Thm_GroundTheory_ProfCoh_IsUnramifiedOutside_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory GroundTheory.GroupCoh
universe u
noncomputable section
variable {k G G' : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G'] {ι ι' : Type u} {H : ι → Type u}
  {H' : ι' → Type u} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)] [∀ i, IsTopologicalGroup (H i)]
  [∀ j, Group (H' j)] [∀ j, TopologicalSpace (H' j)] [∀ j, IsTopologicalGroup (H' j)]
  (φ : ∀ i, H i →ₜ* G) (φ' : ∀ j, H' j →ₜ* G') (θ : G ≃ₜ* G') (e : ι ≃ ι') (ψ : ∀ i, H i ≃ₜ* H' (e i))
  (hcomm : ∀ i h, θ (φ i h) = φ' (e i) (ψ i h))
variable {A' B' C' : Rep.{u} k G'} [IsDiscreteRep A'] [IsDiscreteRep B'] [IsDiscreteRep C']
  {A B C : Rep.{u} k G} [IsDiscreteRep A] [IsDiscreteRep B] [IsDiscreteRep C]
  (fA : Rep.res θ.toMulEquiv.toMonoidHom A' ⟶ A) (fB : Rep.res θ.toMulEquiv.toMonoidHom B' ⟶ B)
  (fC : Rep.res θ.toMulEquiv.toMonoidHom C' ⟶ C) (μ' : A' ⊗ B' ⟶ C') (μ : A ⊗ B ⟶ C)
  (hμ : (Rep.resFunctor θ.toMulEquiv.toMonoidHom).map μ' ≫ fC =
    resTensorHom θ.toMulEquiv.toMonoidHom fA fB ≫ μ)
omit [IsTopologicalGroup G] [IsTopologicalGroup G']
include hμ
namespace GroundTheory.ProfCoh
theorem _root_.solution {r s n : ℕ} (hh : r + s = n)
    (y₀ : (piComplex fun j => cochainsComplex (Rep.res (φ' j).toMonoidHom A')).X r)
    (w₀ : (piComplex fun j => cochainsComplex (Rep.res (φ' j).toMonoidHom B')).X s) :
    ((transportLocal φ φ' θ e ψ hcomm fC).f n).hom
        ((LeibnizPairing.pi fun j => cupLeibniz (A := Rep.res (φ' j).toMonoidHom A') (B := Rep.res (φ' j).toMonoidHom B')
        (C := Rep.res (φ' j).toMonoidHom C') ((Rep.resFunctor (φ' j).toMonoidHom).map μ')).μ hh y₀ w₀) =
      (LeibnizPairing.pi fun i => cupLeibniz (A := Rep.res (φ i).toMonoidHom A) (B := Rep.res (φ i).toMonoidHom B)
        (C := Rep.res (φ i).toMonoidHom C) ((Rep.resFunctor (φ i).toMonoidHom).map μ)).μ hh
        (((transportLocal φ φ' θ e ψ hcomm fA).f r).hom y₀) (((transportLocal φ φ' θ e ψ hcomm fB).f s).hom w₀) := by
  funext i
  change ((cochainsMapAlong (ψ i).toMulEquiv.toMonoidHom (p2mBaseTransport_continuous_mulEquiv_toMonoidHom (ψ i))
      (transportLocalMor φ φ' θ e ψ hcomm fC i)).f n).hom
        (cupPairingCochains (A := Rep.res (φ' (e i)).toMonoidHom A') (B := Rep.res (φ' (e i)).toMonoidHom B')
          (C := Rep.res (φ' (e i)).toMonoidHom C') ((Rep.resFunctor (φ' (e i)).toMonoidHom).map μ') hh
          (y₀ (e i)) (w₀ (e i))) =
    cupPairingCochains (A := Rep.res (φ i).toMonoidHom A) (B := Rep.res (φ i).toMonoidHom B)
      (C := Rep.res (φ i).toMonoidHom C) ((Rep.resFunctor (φ i).toMonoidHom).map μ) hh
      (((cochainsMapAlong (ψ i).toMulEquiv.toMonoidHom (p2mBaseTransport_continuous_mulEquiv_toMonoidHom (ψ i))
        (transportLocalMor φ φ' θ e ψ hcomm fA i)).f r).hom (y₀ (e i)))
      (((cochainsMapAlong (ψ i).toMulEquiv.toMonoidHom (p2mBaseTransport_continuous_mulEquiv_toMonoidHom (ψ i))
        (transportLocalMor φ φ' θ e ψ hcomm fB i)).f s).hom (w₀ (e i)))
  exact cochainsMapAlong_cupPairingCochains (ψ i).toMulEquiv.toMonoidHom (p2mBaseTransport_continuous_mulEquiv_toMonoidHom (ψ i))
    (A := Rep.res (φ' (e i)).toMonoidHom A') (B := Rep.res (φ' (e i)).toMonoidHom B')
    (C := Rep.res (φ' (e i)).toMonoidHom C') (A₁ := Rep.res (φ i).toMonoidHom A)
    (B₁ := Rep.res (φ i).toMonoidHom B) (C₁ := Rep.res (φ i).toMonoidHom C)
    (transportLocalMor φ φ' θ e ψ hcomm fA i) (transportLocalMor φ φ' θ e ψ hcomm fB i)
    (transportLocalMor φ φ' θ e ψ hcomm fC i) ((Rep.resFunctor (φ' (e i)).toMonoidHom).map μ')
    ((Rep.resFunctor (φ i).toMonoidHom).map μ)
    (transportLocalMor_pairing φ φ' θ e ψ hcomm fA fB fC μ' μ hμ i) hh (y₀ (e i)) (w₀ (e i))
end GroundTheory.ProfCoh
