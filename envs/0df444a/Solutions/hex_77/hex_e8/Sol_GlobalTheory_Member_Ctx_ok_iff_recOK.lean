-- Prove2me | solution 1 for GlobalTheory.Member.Ctx.ok_iff_recOK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:12:40.794198+00:00
-- url     : https://prove2.me/submissions/773d4e32-3364-4bef-b988-cc2eb3ff61da

import Mathlib
import Definitions.hex_ae.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonalBis
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_eb.hex_c0.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_NormConst
import Definitions.hex_12.hex_99.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_Hat1
import Definitions.hex_7e.hex_50.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_MarkSpec
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Theorems.hex_0a.hex_34.Thm_GlobalTheory_Member_isom_iff_model
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Member
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj
open scoped TensorProduct Matrix Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E}
variable {Dw : Datum H} {l : Level H}
open GlobalTheory.Member.Ctx
variable {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {V : HSp D} {r : ℕ} (C : Ctx Xo c σ V r)
namespace GlobalTheory.Member.Ctx
theorem _root_.solution : C.OK ↔ GlobalTheory.RecDict.RecOK C.M V C.hr C.ι C.th C.x₀ ∧
    (H.rt : D.host.E) = D.host.sqrtMinusD ∧ H.rt0 = D.host.φ₀ D.host.sqrtMinusD ∧ 1 ≤ Dw.p + Dw.q ∧ l.A = 1 ∧
    GoodEmb c σ ∧ ∀ τ, Formalism.MainNotions.StandardLattice.IsInfEmb τ (C.θ τ) := by
  constructor
  · intro h
    exact ⟨⟨h.base, h.modelW, h.iota.emb, (isom_iff_model Dw V C.hr C.ι).1 h.iota.isom, fun _ τ => h.inf τ.1,
      h.orth⟩, h.iota.rt, h.iota.rt0, h.pos, h.lA, h.good, h.inf⟩
  · rintro ⟨⟨h1, h2, h3, h4, -, h6⟩, k1, k2, k3, k4, k5, k6⟩
    exact ⟨⟨k1, k2, h3, (isom_iff_model Dw V C.hr C.ι).2 h4⟩, k3, k4, k5, h1, h2, k6, h6⟩
end GlobalTheory.Member.Ctx
