-- Prove2me | solution 1 for Formalism.L2.Col.Deco.Ok.smul_Lsh_mem_N
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T07:01:30.622057+00:00
-- url     : https://prove2.me/submissions/6cb5d118-3220-4f7c-baee-0df011da699e

import Mathlib
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Theorems.hex_88.hex_97.Thm_Formalism_L2_Col_Deco_Ok_smul_N_mem_L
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
    (ha : ∀ P : ST, cO E a ∈ P.1.asIdeal) {x : Sp E n} (hx : x ∈ d.Lsh) : a • x ∈ d.N := by
  have hu : dual (hStd E n) d.N = d.N := hd.uni
  rw [← hu, mem_dual_lemma_2]
  intro y hy
  have e : hStd E n y (a • x) = hStd E n (cO E a • y) x := by
    rw [hStd_osmul_left, cO_cO]
  rw [e]
  exact (mem_dual_lemma_2 d.L x).mp hx _ (hd.smul_N_mem_L ha hy)
end Deco.Ok
end Formalism.L2.Col
