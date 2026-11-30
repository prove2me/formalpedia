-- Prove2me | solution 1 for DiscreteGroups.sglob.LConvU.hop_integral_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T06:28:33.280512+00:00
-- url     : https://prove2.me/submissions/dac187af-8a19-4c7e-9151-327078eb7295

import Mathlib
import Definitions.hex_38.hex_5d.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvUnifB
import Definitions.hex_ce.hex_43.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvUnif
import Theorems.hex_a2.hex_e5.Thm_DiscreteGroups_sglob_LConvU_hop_mul
import Theorems.hex_eb.hex_c8.Thm_GroundTheory_Automorphic_GLnLocal_conj_mem_congruenceSubgroup
import Theorems.hex_cd.hex_ed.Thm_GroundTheory_Automorphic_HeckeAlgebra_mul_apply
import Theorems.hex_b3.hex_fa.Thm_GroundTheory_Automorphic_fixedProj_apply_act


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConvU
open GroundTheory.Automorphic GroundTheory.Automorphic.Cartan GroundTheory.Automorphic.Parabolic Matrix
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ (GL (Fin n) F) V}
  (hρ : GroundTheory.Automorphic.IsSmooth ρ) {r : ℕ}
  (hKc : IsCompact (GLnLocal.congruenceSubgroup F n r : Set (GL (Fin n) F)))
  (hKo : IsOpen (GLnLocal.congruenceSubgroup F n r : Set (GL (Fin n) F)))
include hρ hKc hKo
namespace DiscreteGroups.sglob.LConvU
theorem _root_.solution {k : GL (Fin n) F} (hk : k ∈ GLnLocal.integralGL F n)
    (g : GL (Fin n) F) :
    hop ρ hρ hKc hKo k * hop ρ hρ hKc hKo g = hop ρ hρ hKc hKo (k * g) := by
  refine hop_mul hρ hKc hKo fun w _ κ hκ => ?_
  rw [show k * κ * g = (k * κ * k⁻¹) * (k * g) by group, map_mul, Module.End.mul_apply,
    fixedProj_apply_act hρ hKc hKo (GLnLocal.conj_mem_congruenceSubgroup F n hk hκ)]
end DiscreteGroups.sglob.LConvU
