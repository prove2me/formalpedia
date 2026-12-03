-- Prove2me | solution 1 for Formalism.L2.Col.Deco.Ok.smul_N_mem_L
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T06:59:27.258602+00:00
-- url     : https://prove2.me/submissions/5b51b3f9-a8e3-4593-90f9-101422d97c03

import Mathlib
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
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
theorem _root_.solution {d : Deco E n ST SG} (hd : d.Ok) {a : 𝓞 E}
    (ha : ∀ P : ST, a ∈ P.1.asIdeal) {x : Sp E n} (hx : x ∈ d.N) : a • x ∈ d.L := by
  refine Submodule.subset_span ⟨Submodule.smul_mem _ a hx, fun P => ?_⟩
  rw [hd.f_smul P a x (mem_localized_of_mem P.1 d.N hx), Ideal.Quotient.eq_zero_iff_mem.mpr (ha P), zero_mul]
end Deco.Ok
end Formalism.L2.Col
