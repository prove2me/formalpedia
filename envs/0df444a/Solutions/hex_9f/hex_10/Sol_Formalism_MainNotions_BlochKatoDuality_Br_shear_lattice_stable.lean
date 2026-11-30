-- Prove2me | solution 1 for Formalism.MainNotions.BlochKatoDuality.Br.shear_lattice_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:46:39.704909+00:00
-- url     : https://prove2.me/submissions/523f8a27-f91d-4a7f-8045-b35648820324

import Definitions.hex_eb.hex_bc.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoDuality
import Definitions.hex_3d.hex_ce.Def_Formalism_WachLatticeTwists_LatticeDualFibres_PropLocContOfLattices
import Definitions.hex_49.hex_2d.Def_Formalism_WeaklyAdmissibleFiltrations_PhtGalois
import Definitions.hex_e3.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamificationTwoAndConjugationAtQAndD
import Theorems.hex_57.hex_07.Thm_Formalism_MainNotions_BlochKatoDuality_Br_mem_integers_iff_alt
import Theorems.hex_47.hex_63.Thm_Formalism_MainNotions_BlochKatoDuality_Br_cyclotomic_mul_mem_integers
import Theorems.hex_bd.hex_0c.Thm_Formalism_MainNotions_BlochKatoDuality_Br_equivariance_defect_mem_lattice
import Theorems.hex_3e.hex_b7.Thm_Formalism_MainNotions_BlochKatoDuality_Br_shear_pairing_mem_integers

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Module
open Formalism.NG (KO annih)
open Formalism Formalism.MainNotions Formalism.MainNotions.BlochKatoDuality
open Formalism.MainNotions.BlochKatoDuality.Br
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR] [TopologicalSpace Qp]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [IsTopologicalRing LL]
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra O LL]
    [IsFractionRing O LL]
namespace Formalism.MainNotions.BlochKatoDuality.Br
theorem _root_.solution (L1 : Lattice (O := O) (charRep (cycLL PD LL))) (hL1 : L1.T = OL O LL)
    {X U X' U' : GRep G Qp LL O} (PX : X.V →ₗ[LL] X'.V →ₗ[LL] LL)
    (PU : U.V →ₗ[LL] U'.V →ₗ[LL] LL) (LT : Lattice (O := O) U.ρ) (LT' : Lattice (O := O) U'.ρ)
    (hXX' : IsDual1 PD X.ρ X'.ρ PX) (hTT' : IsDualLat1 PD LT LT' PU)
    (LY : Lattice (O := O) X.ρ) (φ : ↥LY.T →ₗ[O] (U.V ⧸ LT.T)) (hφ : IsGMapD LY LT φ)
    (ψ : X.V →ₗ[LL] U.V) (hψ : ∀ y : ↥LY.T, φ y = Submodule.Quotient.mk (ψ y))
    (ψt : U'.V →ₗ[LL] X'.V) (hψt : ∀ x f, PX x (ψt f) = PU (ψ x) f) (g : G)
    (p : U'.V × X'.V) (hp : p ∈ shear LT'.T (dualS PX LY.T) ψt) :
    (prodRep U' X').ρ g p ∈ shear LT'.T (dualS PX LY.T) ψt := by
  refine ⟨LT'.stable g _ hp.1, ?_⟩
  intro y hy
  apply mem_integers_iff_alt.1
  have hy' : X.ρ g⁻¹ y ∈ LY.T := LY.stable _ _ hy
  have e1 : PX y (X'.ρ g p.2) = ((cycLL PD LL g : LLˣ) : LL) * PX (X.ρ g⁻¹ y) p.2 := by
    rw [← hXX'.1, Representation.self_inv_apply]
  have e2 : PU (ψ y) (U'.ρ g p.1) = ((cycLL PD LL g : LLˣ) : LL) * PU (U.ρ g⁻¹ (ψ y)) p.1 := by
    rw [← hTT'.1.1, Representation.self_inv_apply]
  have e3 : PX y (((prodRep U' X').ρ g p).2 - ψt ((prodRep U' X').ρ g p).1) =
      ((cycLL PD LL g : LLˣ) : LL) * ((PX (X.ρ g⁻¹ y) p.2 - PU (ψ (X.ρ g⁻¹ y)) p.1) -
        PU (U.ρ g⁻¹ (ψ y) - ψ (X.ρ g⁻¹ y)) p.1) := by
    change PX y (X'.ρ g p.2 - ψt (U'.ρ g p.1)) = _
    rw [map_sub, hψt, e1, e2, map_sub, LinearMap.sub_apply]
    ring
  rw [e3]
  refine cyclotomic_mul_mem_integers PD L1 hL1 g (Submodule.sub_mem _ (shear_pairing_mem_integers PX PU LY.T ψ ψt hψt LT'.T p hp _ hy')
    (mem_integers_iff_alt.2 ((hTT'.2 p.1).1 hp.1 _ (equivariance_defect_mem_lattice LY LT φ hφ ψ hψ g⁻¹ y hy))))
end Formalism.MainNotions.BlochKatoDuality.Br
