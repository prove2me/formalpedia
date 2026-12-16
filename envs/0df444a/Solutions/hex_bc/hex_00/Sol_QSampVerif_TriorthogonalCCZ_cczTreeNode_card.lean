-- Prove2me | solution 1 for QSampVerif.TriorthogonalCCZ.cczTreeNode_card
-- status  : ACCEPTED   (prove)
-- author  : @ethanlee515
-- created : 2026-12-16T15:55:05.845571+00:00
-- url     : https://prove2.me/submissions/63acab99-b70b-45c3-8b7f-388a69535172

/-
Source adapted from https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeTreeOrder.lean.
MIT License

Copyright (c) 2026 Yi Lee

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

import Definitions.hex_b1.hex_d5.Def_QSampVerif_CCZTreeAddresses
import Theorems.hex_c9.hex_f1.Thm_QSampVerif_TriorthogonalCCZ_cczTreeNodeOrder_length

set_option autoImplicit false
open QSampVerif.TriorthogonalCCZ

theorem solution (depth : ℕ) : Fintype.card (CCZTreeNode depth) = (14^depth-1)/13 := by
  rw [← cczTreeNodeOrder_length depth,cczTreeNodeOrder_length_sum,Fintype.card_sigma]
  simp only [Fintype.card_fin]
