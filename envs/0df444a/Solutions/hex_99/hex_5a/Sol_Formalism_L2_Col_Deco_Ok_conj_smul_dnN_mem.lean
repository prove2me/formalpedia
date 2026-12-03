-- Prove2me | solution 1 for Formalism.L2.Col.Deco.Ok.conj_smul_dnN_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T07:01:31.12381+00:00
-- url     : https://prove2.me/submissions/33cea069-5d3f-4eb1-9a57-57429b48c253

import Mathlib
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Theorems.hex_2e.hex_66.Thm_Formalism_L2_Col_Deco_Ok_smul_mem_kerAt
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
namespace Formalism.L2.Col
namespace Deco.Ok
theorem _root_.solution {d : Deco E n ST SG} (hd : d.Ok) (P : ST) {a : 𝓞 E}
    (ha : a ∈ (conjPrime₂ P.1).asIdeal) {x : Sp E n} (hx : x ∈ d.dnN P) : a • x ∈ d.kerAt P := by
  have hIN : P.1.asIdeal • d.N ≤ d.kerAt P :=
    Submodule.smul_le.2 fun r hr y hy => hd.smul_mem_kerAt P hr hy
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
  rw [smul_add]
  refine Submodule.add_mem _ (Submodule.smul_mem _ a hy) ?_
  refine Submodule.smul_induction_on hz (fun r hr u hu => ?_) (fun u v hu hv => ?_)
  · rw [smul_comm]
    exact hIN (Submodule.smul_mem_smul hr (conj_smul_dual_mem hd.uni hIN ha hu))
  · rw [smul_add]
    exact Submodule.add_mem _ hu hv
end Deco.Ok
end Formalism.L2.Col
