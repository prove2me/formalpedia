-- Prove2me | solution 1 for Formalism.MainNotions.N.KHf.fZ_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:45:50.395158+00:00
-- url     : https://prove2.me/submissions/b0c0f8a7-a4c8-4fa5-8f7c-31c3c348c38d

import Definitions.hex_90.hex_e4.Def_Formalism_AdmissibleDesigns_NonemptyPl
import Definitions.hex_ba.hex_f2.Def_Formalism_WeaklyAdmissibleFiltrations_CrystallineStableLifts_Galois
import Definitions.hex_8a.hex_7d.Def_Formalism_AdmissibleDesigns_FiniteClassesContinuousLattice
import Theorems.hex_e5.hex_c5.Thm_Formalism_MainNotions_N_KHf_finZ_map
import Theorems.hex_8d.hex_cf.Thm_Formalism_MainNotions_N_KHf_fZ_pos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
set_option linter.style.haveILetI false
open Formalism.BasicNotions Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KHf
open Module TensorProduct Formalism.WeaklyAdmissibleFiltrations
open Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.NG
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i) {n : ℕ}
  {V : Type} [AddCommGroup V] [Module (FractionRing (D.nd.O i)) V] [Module (D.nd.O i) V]
    [IsScalarTower (D.nd.O i) (FractionRing (D.nd.O i)) V]
  {W : Type} [AddCommGroup W] [Module (FractionRing (D.nd.O i)) W] [Module (D.nd.O i) W]
    [IsScalarTower (D.nd.O i) (FractionRing (D.nd.O i)) W]
  {M : Type} [AddCommGroup M] [Module (D.nd.O i) M]
namespace Formalism.MainNotions.N.KHf
theorem _root_.solution (ρ : Representation (D.nd.O i) ↥(Γn i dc n) V) (ρ' : Representation (D.nd.O i) ↥(Γn i dc n) W)
    (f : V →ₗ[D.nd.O i] W) (hf : ∀ g v, f (ρ g v) = ρ' g (f v)) (c : ↥(Γn i dc n) → V)
    (hc : c ∈ fZ i dc n ρ) : (fun g => f (c g)) ∈ fZ i dc n ρ' := by
  by_cases hn : K.plOf i dc n ∈ placesOver D.host.E (D.nd.l i)
  · rw [fZ_pos i dc ρ hn] at hc
    rw [fZ_pos i dc ρ' hn]
    exact finZ_map _ _ ρ ρ' _ f hf c hc
  · unfold fZ
    rw [dif_neg hn]
    trivial
end Formalism.MainNotions.N.KHf
