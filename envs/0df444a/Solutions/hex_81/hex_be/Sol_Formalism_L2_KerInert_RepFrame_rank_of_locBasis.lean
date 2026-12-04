-- Prove2me | solution 1 for Formalism.L2.KerInert.RepFrame.rank_of_locBasis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T19:04:58.844498+00:00
-- url     : https://prove2.me/submissions/41d5872d-e529-4d1e-bddf-1cadb07717db

import Definitions.hex_32.hex_cb.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsRepFrame
import Definitions.hex_d4.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntBasis
import Definitions.hex_a8.hex_cd.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FrLocB
import Definitions.hex_84.hex_5d.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PHfTrace
import Definitions.hex_5a.hex_b3.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThU
import Definitions.hex_df.hex_85.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_BaseEx
import Definitions.hex_4c.hex_73.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepTrace
import Theorems.hex_bf.hex_4a.Thm_Formalism_L2_KerInert_RepFrame_span_top_of_locBasis
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_78.hex_77.Thm_Formalism_L2_Ker_cardTau


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.RepFrame
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric
variable (D : D7)
variable {D}
namespace Formalism.L2.KerInert.RepFrame
theorem _root_.solution {p : ℕ} [Fact p.Prime] {N N' r : ℕ}
    (L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)) (L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E))
    (hL : letI := D.host.cmStar; IsSDLat D.host.E N L) (hL' : letI := D.host.cmStar; IsSDLat D.host.E N' L')
    (b : Fin r → Matrix (Fin N') (Fin N) D.host.E) (hb : LocBasis D p (YYl D L L') b) :
    r = Fintype.card (D.what₂.Tau × Fin N' × Fin N) := by
  have hbas := Module.Basis.mk hb.1 (span_top_of_locBasis L L' hL hL' hb)
  have h1 := Module.finrank_eq_card_basis hbas
  rw [Module.finrank_matrix, Fintype.card_fin, Fintype.card_fin] at h1
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Formalism.L2.Ker.cardTau D]
  rw [Fintype.card_fin] at h1
  rw [← h1]; ring
end Formalism.L2.KerInert.RepFrame
