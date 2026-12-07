-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Ar_abelian__LamModel_exists_basis_eced7dc0cce5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T21:22:35.422563+00:00
-- url     : https://prove2.me/submissions/29e264a4-30bf-48a4-ab04-25cb6de43fbf

import Mathlib
import Definitions.hex_93.hex_3e.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_LamLevel
import Definitions.hex_a1.hex_cf.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_NormEmbeddingHostFormConstantEq
import Definitions.hex_08.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AlgebraicLawsModuliSchemeGoodLevel
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_87.hex_ec.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_NormSSqFrameOf
import Theorems.hex_2e.hex_a4.Thm_Formalism_L2_PjFree_cuspFD_ofPj
import Theorems.hex_e2.hex_12.Thm_Formalism_L2_PjFree_goodEmb_goodOf
import Theorems.hex_63.hex_4d.Thm_Formalism_L2_PjFree_isUnf_ofPj
import Theorems.hex_f3.hex_93.Thm_Formalism_L2_Pj_goodEmb_goodOf
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_e5.hex_e0.Thm_GlobalTheory_cuspForms_finiteDimensional_of_isUnf
import Theorems.hex_9e.hex_8e.Thm_GlobalTheory_firstFiveLaws


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.abelian₂ GlobalTheory.CompanionTheory.Ar.abelian₂.LamModel
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open Formalism.NormVectorIdentities.Items Formalism.L2.DIV
open scoped Matrix ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.CompanionTheory.Ar.abelian₂.LamModel
theorem _root_.solution {D : D7} {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E} {Dw : Datum H} {l : Level H}
    {Xo : Moduli Dw l} {c : Coeff l} {U : ∀ σ : c.F →+* ℂ, Unf Xo c σ D.R.r} {V : HSp D}
    {dict : ∀ σ : c.F →+* ℂ, GA D V → Σ k, Frame ((U σ).X k).Ψ D.R.r} (h : LevelLaws U V dict)
    (a : (D.host.E →+* ℂ) × ℕ → ℕ) (n : ℕ) (hd : Dom a n) :
    ∃ N : ℕ, Nonempty (Module.Basis (Fin N) c.F (cusp Xo c U a n)) := by
  have h0 : GoodEmb c (goodOf c c.F.val.toRingHom) := goodEmb_goodOf c _
  have hF : CuspFD Xo c U := (Formalism.L2.PjFree.cuspFD_ofPj U).1
    (GlobalTheory.cuspForms_finiteDimensional_of_isUnf GlobalTheory.firstFiveLaws.1.secBaseChange _ H Dw l Xo c _
      (fun σ => Formalism.L2.PjFree.Unf.ofPj (U σ)) _ h0 ((Formalism.L2.PjFree.isUnf_ofPj (U _)).2 (h.unf _ h0)))
  haveI := hF a n hd
  haveI : Module.Free c.F (cusp Xo c U a n) := Module.Free.of_divisionRing _ _
  exact ⟨_, ⟨Module.finBasis c.F _⟩⟩
end GlobalTheory.CompanionTheory.Ar.abelian₂.LamModel
