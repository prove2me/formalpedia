-- Prove2me | solution 1 for GlobalTheory.T.cusp_section_extends_component
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-17T22:54:05.533178+00:00
-- url     : https://prove2.me/submissions/0231758e-202e-4d7f-9e2c-133dc1208586

import Mathlib
import Definitions.hex_41.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspSectionExtendsComponent
import Mathlib
import Definitions.hex_76.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeVolSlopeOfTendsto
import Definitions.hex_01.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspSectionExtendsComponentStatement
import Theorems.hex_a8.hex_22.Thm_GlobalTheory_CovHt_Link_exists_cusp_of_isCuspSec
import Theorems.hex_74.hex_ee.Thm_GlobalTheory_ShFam_FinalTheorems_unf
import Theorems.hex_a3.hex_46.Thm_GlobalTheory_ShFam_UnfFam_unf
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (A : Amb D) (N j : ℕ) (S : Sig A N j) (κ : Lv A) (s : FinalTheorems S κ) (Φ : s.Flag) (k : s.Comp) (Z : Comp s.Xo κ.c), Over Φ k Z → ∀ la : AllWt.Weight S.Dw, (∀ τ, Antitone (la τ)) → ∀ f, IsCuspSec Φ k la f → ∃ g ∈ cuspOn (unf s) Z (wtOf S.Dw la 0), (Φ.C k).val g = f := by
  first | exact @GlobalTheory.CovHt.Link.exists_cusp_of_isCuspSec | exact GlobalTheory.CovHt.Link.exists_cusp_of_isCuspSec | (intros; apply GlobalTheory.CovHt.Link.exists_cusp_of_isCuspSec <;> assumption)
end _root_.GlobalTheory.T
