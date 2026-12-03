-- Prove2me | solution 1 for Formalism.MainNotions.N.KHf.finLoc_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:45:53.178211+00:00
-- url     : https://prove2.me/submissions/e1de51ca-0cea-4f35-aa56-ec7186ad79bb

import Definitions.hex_90.hex_e4.Def_Formalism_AdmissibleDesigns_NonemptyPl
import Definitions.hex_ba.hex_f2.Def_Formalism_WeaklyAdmissibleFiltrations_CrystallineStableLifts_Galois
import Definitions.hex_8a.hex_7d.Def_Formalism_AdmissibleDesigns_FiniteClassesContinuousLattice
import Theorems.hex_e5.hex_c5.Thm_Formalism_MainNotions_N_KHf_finZ_map
import Theorems.hex_5d.hex_e5.Thm_Formalism_MainNotions_N_KHf_liftK_mkK
import Theorems.hex_bd.hex_b8.Thm_Formalism_MainNotions_N_KHf_liftK_equiv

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
variable {O : Type} [CommRing O] [IsDomain O] {LL : Type} [Field LL] [TopologicalSpace LL]
  (e : FractionRing O ≃+* LL) {Qp : Type} [Field Qp] [Algebra Qp LL]
  {Γ G : Type} [Group Γ] [Group G] [TopologicalSpace G] {K₀ Kk B BdR : Type} [Field K₀] [Field Kk]
    [Algebra Qp K₀] [Algebra Qp Kk] [Algebra K₀ Kk] [IsScalarTower Qp K₀ Kk]
    [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra Kk BdR] [IsScalarTower Qp Kk BdR]
    [IsScalarTower K₀ Kk BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ Kk B BdR) (ι : G →* Γ)
  {V : Type} [AddCommGroup V] [Module (FractionRing O) V] [Module O V] [IsScalarTower O (FractionRing O) V]
  (ρ : Representation O Γ V)
  {M : Type} [AddCommGroup M] [Module O M]
namespace Formalism.MainNotions.N.KHf
theorem _root_.solution (ρM : Representation O Γ M) (f : M →ₗ[O] V) (hf : ∀ g m, f (ρM g m) = ρ g (f m))
    (c : Γ → M) (hc : c ∈ finLoc e PD ι ρM) : (fun g => f (c g)) ∈ finZ e PD ρ ι := by
  have h := finZ_map e PD (locRep ρM) ρ ι (liftK f) (liftK_equiv ρ ρM f hf) _ hc
  have e2 : (fun g => f (c g)) = (fun g => liftK f (mkK (c g))) := by
    funext g
    rw [liftK_mkK]
  rw [e2]
  exact h
end Formalism.MainNotions.N.KHf
