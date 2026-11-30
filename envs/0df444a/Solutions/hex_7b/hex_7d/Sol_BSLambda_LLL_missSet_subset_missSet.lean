-- Prove2me | solution 1 for BSLambda.LLL.missSet_subset_missSet
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T00:59:58.647902+00:00
-- url     : https://prove2.me/submissions/de4af545-4ca9-4161-a0bb-b29fbad32ee6

module
public import Definitions.hex_6b.hex_95.Def_LeanPool_BlockSpectralSensitivity_LLL_Asymmetric
public import Definitions.hex_3a.hex_ec.Def_LeanPool_BlockSpectralSensitivity_Construction_Basic
public import Definitions.hex_e0.hex_50.Def_LeanPool_BlockSpectralSensitivity_Numerics_Binomial
public import Definitions.hex_ed.hex_c3.Def_LeanPool_BlockSpectralSensitivity_LLL_Obstruction

set_option autoImplicit true
@[expose] public section
public section
open BSLambda
open BSLambda.LLL
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {r : ℕ}
omit [Fintype ι] [DecidableEq ι]
variable {Arc : ι → ι → Bool} {γ γ' : ι → ι → Fin r} {Z : ι → Finset (Fin r)}
  {T T' S : Finset ι} {i j : ι}
namespace BSLambda.LLL
theorem _root_.solution (hT : T ⊆ T') : missSet Arc γ Z T i ⊆ missSet Arc γ Z T' i :=
  Finset.filter_subset_filter _ hT
end BSLambda.LLL
