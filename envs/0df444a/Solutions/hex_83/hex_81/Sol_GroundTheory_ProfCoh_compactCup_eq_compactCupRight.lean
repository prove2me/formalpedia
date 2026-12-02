-- Prove2me | solution 1 for GroundTheory.ProfCoh.compactCup_eq_compactCupRight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T10:15:38.180618+00:00
-- url     : https://prove2.me/submissions/69e94d9d-7a32-4990-99e4-d7afe86d789c

import Mathlib
import Definitions.hex_4b.hex_fd.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_CupLeibniz
import Definitions.hex_56.hex_e9.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_ConeSymmetry
import Definitions.hex_52.hex_f9.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology
import Definitions.hex_81.hex_e4.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_DeltaPairing
import Definitions.hex_58.hex_3e.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_CompactCupEqCompactCupRight
import Theorems.hex_43.hex_c0.Thm_GroundTheory_ProfCoh_cupCochain_tensorHom_eq
import Theorems.hex_9a.hex_b6.Thm_P2M_GroundTheory_ProfCoh_cupCochain_tensorHom_eq__ec619f25ac29
import Theorems.hex_3d.hex_fb.Thm_GroundTheory_ProfCoh_LeibnizPairing_coconeLeft_homology_eq_coconeRight_homology
import Theorems.hex_13.hex_b3.Thm_GroundTheory_ProfCoh_localRes_cupPairingCochains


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
open CategoryTheory Limits MonoidalCategory GroundTheory.GroupCoh
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ι : Type u} {H : ι → Type u} [∀ v, Group (H v)] [∀ v, TopologicalSpace (H v)]
  [∀ v, IsTopologicalGroup (H v)] (φ : ∀ v, H v →ₜ* G)
variable {A B C : Rep.{u} k G} [IsDiscreteRep A] [IsDiscreteRep B] [IsDiscreteRep C]
  {Aᵥ Bᵥ Cᵥ : ∀ v, Rep.{u} k (H v)} [∀ v, IsDiscreteRep (Aᵥ v)] [∀ v, IsDiscreteRep (Bᵥ v)]
  [∀ v, IsDiscreteRep (Cᵥ v)] {a : ∀ v, Rep.res (φ v).toMonoidHom A ⟶ Aᵥ v}
  {b : ∀ v, Rep.res (φ v).toMonoidHom B ⟶ Bᵥ v} {c : ∀ v, Rep.res (φ v).toMonoidHom C ⟶ Cᵥ v}
  (μ : A ⊗ B ⟶ C) (μᵥ : ∀ v, Aᵥ v ⊗ Rep.res (φ v).toMonoidHom B ⟶ Cᵥ v)
  (μᵥ' : ∀ v, Rep.res (φ v).toMonoidHom A ⊗ Bᵥ v ⟶ Cᵥ v) (μᵥ'' : ∀ v, Aᵥ v ⊗ Bᵥ v ⟶ Cᵥ v)
  (hμ : ∀ v, (Rep.resFunctor (φ v).toMonoidHom).map μ ≫ c v =
    resTensorHom (φ v).toMonoidHom (a v) (𝟙 _) ≫ μᵥ v)
  (hμ' : ∀ v, (Rep.resFunctor (φ v).toMonoidHom).map μ ≫ c v =
    resTensorHom (φ v).toMonoidHom (𝟙 _) (b v) ≫ μᵥ' v)
namespace GroundTheory.ProfCoh
theorem _root_.solution (hL : ∀ v, μᵥ v = (𝟙 _ ⊗ₘ b v) ≫ μᵥ'' v)
    (hR : ∀ v, μᵥ' v = (a v ⊗ₘ 𝟙 _) ≫ μᵥ'' v) {r s n : ℕ} (h : r + s = n)
    (x : compactCohomology φ A Aᵥ a r) (y : compactCohomology φ B Bᵥ b s) :
    compactCup φ μ μᵥ hμ h x ((compactToGlobal φ B Bᵥ b s).hom y) =
      compactCupRight φ μ μᵥ' hμ' h ((compactToGlobal φ A Aᵥ a r).hom x) y :=
  LeibnizPairing.coconeLeft_homology_eq_coconeRight_homology (fA := localRes φ A Aᵥ a)
    (fB := localRes φ B Bᵥ b) (fC := localRes φ C Cᵥ c)
    (LeibnizPairing.pi fun v => cupLeibniz (μᵥ'' v))
    (localRes φ A (fun v => Rep.res (φ v).toMonoidHom A) fun _ => 𝟙 _)
    (localRes φ B (fun v => Rep.res (φ v).toMonoidHom B) fun _ => 𝟙 _)
    (LeibnizPairing.pi fun v => cupLeibniz (μᵥ v)) (LeibnizPairing.pi fun v => cupLeibniz (μᵥ' v))
    (fun {_ _ _} h' u y' => funext fun v => cochainOf_injective (funext fun σ =>
      cupCochain_tensorHom_eq (μᵥ v) (μᵥ'' v) (b v) (hL v) h' (cochainOf (Aᵥ v) (u v))
        (fun τ => cochainOf B y' (⇑(φ v).toMonoidHom ∘ τ)) σ))
    (fun {_ _ _} h' x' w => funext fun v => cochainOf_injective (funext fun σ =>
      cupCochain_tensorHom_eq' (μᵥ' v) (μᵥ'' v) (a v) (hR v) h'
        (fun τ => cochainOf A x' (⇑(φ v).toMonoidHom ∘ τ)) (cochainOf (Bᵥ v) (w v)) σ))
    (cupLeibniz μ) (localRes_cupPairingCochains φ μ μᵥ hμ)
    (localRes_cupPairingCochains φ μ μᵥ' hμ') h x y
end GroundTheory.ProfCoh
