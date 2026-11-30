-- Prove2me | solution 1 for UpperTheory.V.Z.Kato.Sym.PT.ptGam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:56:56.926455+00:00
-- url     : https://prove2.me/submissions/e4675ce2-941b-43d9-9aa6-c637f8c281e5

import Definitions.hex_b7.hex_ee.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_UniformizerIntegrality_PtTopOf
import Definitions.hex_3d.hex_d6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_UniformizerIntegrality_EdgeGeo
import Definitions.hex_91.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_UniformizerIntegrality_FixInv
import Definitions.hex_f4.hex_81.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_UniformizerIntegrality_ChB
import Definitions.hex_ae.hex_18.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_CycSpec
import Definitions.hex_c7.hex_7c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_ExistsAlgebraicClosureLift
import Definitions.hex_6c.hex_fd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_UniformizerIntegrality_TopPtAlt
import Theorems.hex_62.hex_21.Thm_GlobalTheory_K4_TopW_edge_inv
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
import Theorems.hex_92.hex_20.Thm_UpperTheory_V_Z_Kato_Sym_PT_chB
import Theorems.hex_38.hex_6e.Thm_UpperTheory_V_Z_Kato_Sym_PT_cjB
import Theorems.hex_cf.hex_11.Thm_UpperTheory_V_Z_Kato_Sym_PT_edgeGeo
import Theorems.hex_9c.hex_95.Thm_UpperTheory_V_Z_Kato_Sym_admB
import Theorems.hex_53.hex_fd.Thm_UpperTheory_V_Z_Kato_Sym_lgB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub



set_option autoImplicit false
open scoped MatrixGroups Matrix
open GlobalTheory.KZ GlobalTheory.K4 UpperTheory.V.Z.Kato.Sym UpperTheory.V.Z.Kato.Sym.PT
attribute [local instance] algMdl
namespace UpperTheory.V.Z.Kato.Sym.PT
theorem _root_.solution :
    UpperTheory.V.Z.Kato.Sym.PT.PtGam := by
  intro Ω _ _ _ ε X l n M hl hM hdiv u v hu hv huF hvF e he η hη γ hγ
  obtain ⟨-, hmul, hgeo, -, -⟩ := cjB Ω ε X M e he
  obtain ⟨σ, hσ⟩ := (admB Ω ε X).2.2.2.2.2.2.1 (slR X (ofSL γ))
  have hσL : ∀ f ∈ topL X M, σ (io X f) = io X f := by
    intro f hf
    rw [hσ f]
    congr 1
    exact (mem_lev_iff X _ f).1 hf γ hγ
  obtain ⟨hσF, hσg⟩ := hgeo σ hσL
  have hm : 0 < l ^ n := pow_pos hl.pos n
  obtain ⟨-, -, hlg, -, -, -, hcyc⟩ := lgB Ω ε X (l ^ n) hm
  refine ⟨σ, hσ, 1, by simp, ?_⟩
  intro h hh
  have hhF : FixF X M h := fun f _ => hh f
  obtain ⟨-, hhg⟩ := hgeo h (fun f _ => hh f)
  obtain ⟨-, hσiF, -, hσinv⟩ := hmul σ σ hσF hσF
  obtain ⟨h1F, -, h1eq, -⟩ := hmul σ⁻¹ h hσiF hhF
  obtain ⟨-, -, h2eq, -⟩ := hmul (σ⁻¹ * h) σ h1F hσF
  have hU := chB Ω ε X l n M hl hM hdiv u hu.1 huF e he
  have hV := chB Ω ε X l n M hl hM hdiv v hv.1 hvF e he
  have e0 : ka X (l ^ n) 1 h = 0 := by
    simp only [ka, map_one]
    exact hlg 1 1 0 one_ne_zero (by simp)
  have hE := (edgeGeo (topGal X M) (l ^ n) (geo (topF X M) (topL X M) (topBar X M))
    (topChar X M l n u) (topChar X M l n v) η hη.1).1 (cj X M e σ)⁻¹ (inv_mem hσg) (cj X M e h) hhg
  rw [TopW.edge_inv] at hE
  rw [e0]
  simp only [dif, Pt.mv, topPt, (hcyc 1 1).2.1, one_pow, one_mul]
  have k1 : lg X (l ^ n) (σ (e (topRoot X M (l ^ n) u))) (e (topRoot X M (l ^ n) u))
      = ka X (l ^ n) (e (topRoot X M (l ^ n) u)) σ := rfl
  have k2 : lg X (l ^ n) (σ (e (topRoot X M (l ^ n) v))) (e (topRoot X M (l ^ n) v))
      = ka X (l ^ n) (e (topRoot X M (l ^ n) v)) σ := rfl
  rw [k1, k2, hU.2 h hhF, hU.2 σ hσF, hV.2 h hhF, hV.2 σ hσF, h2eq, h1eq, hσinv]
  linear_combination (-1 : ZMod (l ^ n)) * hE
end UpperTheory.V.Z.Kato.Sym.PT
