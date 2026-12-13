-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B4_P01_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:49:39.047398+00:00
-- url     : https://prove2.me/submissions/6f9ed8c2-89fa-4590-bc73-e5a38293e428

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-
Modified from the Google Research Lean release v1.0.0 for Prove2Me.
Split the upstream replay at complete witness trees. Imports use registered Prove2Me modules.

Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/
import Definitions.hex_6f.hex_03.Def_YuHalf_Cert_Data_C4_B4_Base
import Definitions.hex_c3.hex_6d.Def_YuHalf_Cert_Check4Fast

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval
open YuHalf.Cert.Check4Eval
open YuHalf.Cert.Check4Fast
open YuHalf.Cert.Data

namespace YuHalf.Cert.Data

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval
open YuHalf.Cert.Check4Eval
open YuHalf.Cert.Check4Fast

private theorem c4_B4_sub_30_p0 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 38406618 50921503) (.lf 38406618 50921503)) (.spC (.lf 37959162 50250319) (.lf 37959162 50250319))) (.spC (.spC (.lf 37664284 49623167) (.lf 37664284 49623167)) (.spC (.lf 37334859 49110728) (.lf 37280169 48983118)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_30_p1 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 37085413 48610812) (.spC (.lf 37012981 48502163) (.lf 37012981 48502163))) (.spC (.spC (.lf 36940549 48321224) (.lf 36940549 48321224)) (.spC (.lf 36832535 48105197) (.lf 36832535 48105197)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_30_p2 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 36724904 47943854) (.lf 36724904 47943854)) (.spC (.lf 36653246 47782622) (.lf 36653246 47782622))) (.spC (.spC (.lf 36546107 47604070) (.lf 36546107 47604070)) (.spC (.lf 36474798 47461451) (.lf 36474798 47461451)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_30_p3 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 36409611 47295448) (.spT (.lf 36986348 36986348) (.lf 36409611 47277670))) (.spC (.spT (.lf 36930764 36930764) (.lf 36374081 47206627)) (.spT (.lf 36876839 36876839) (.lf 36338577 47135618)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_30_p4 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36824520 36824520) (.lf 36320816 47082345)) (.spT (.lf 36773760 36773760) (.lf 36285364 47011440))) (.spC (.spT (.lf 36724509 36724509) (.lf 36267638 46958270)) (.spT (.lf 36676724 36676724) (.lf 36249937 46905170)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_30_p5 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36630360 36630360) (.lf 36214675 46834602)) (.spT (.lf 36585375 36585375) (.lf 36197001 46781579))) (.spC (.spT (.lf 36541728 36541728) (.lf 36161652 46728521)) (.spT (.lf 36499381 36499381) (.lf 36143995 46675550)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_30_p6 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36458297 36458297) (.lf 36126372 46622579)) (.spT (.lf 36418438 36418438) (.lf 36108732 46587299))) (.spC (.spT (.lf 36379771 36379771) (.lf 36091093 46534362)) (.spT (.lf 36342261 36342261) (.lf 36073470 46481494)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_30_p7 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36305878 36305878) (.lf 36056438 46447903)) (.spT (.lf 36270588 36270588) (.lf 36038833 46395086))) (.spC (.spT (.lf 36236363 36236363) (.lf 36038833 46359901)) (.spT (.lf 36203174 36203174) (.lf 36021244 46324724)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_30_p8 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36170993 36170993) (.lf 36003647 46271941)) (.spT (.lf 36139792 36139792) (.lf 35986067 46236781))) (.spC (.spT (.lf 36109546 36109546) (.lf 35986076 46201656)) (.spT (.lf 36080229 36080229) (.lf 35968504 46166513)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_30_p9 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36051818 36051818) (.lf 35968581 46131584)) (.spT (.lf 36024288 36024288) (.lf 35951027 46096476))) (.spC (.spT (.lf 35997618 35997618) (.lf 35951019 46061359)) (.spT (.lf 35971785 35971785) (.lf 35933473 46026268)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_30_p10 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 35946768 35946768) (.lf 35933473 46008722)) (.spT (.lf 35922546 35922546) (.lf 35915927 45973631))) (.spC (.spT (.lf 35899100 35899100) (.lf 35915936 45938565)) (.spT (.lf 35876411 35876411) (.lf 35915936 45921028)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_30 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 38406618 50921503) (.lf 38406618 50921503)) (.spC (.lf 37959162 50250319) (.lf 37959162 50250319))) (.spC (.spC (.lf 37664284 49623167) (.lf 37664284 49623167)) (.spC (.lf 37334859 49110728) (.lf 37280169 48983118)))) (.spC (.spC (.spC (.lf 37085413 48610812) (.spC (.lf 37012981 48502163) (.lf 37012981 48502163))) (.spC (.spC (.lf 36940549 48321224) (.lf 36940549 48321224)) (.spC (.lf 36832535 48105197) (.lf 36832535 48105197)))) (.spC (.spC (.spC (.lf 36724904 47943854) (.lf 36724904 47943854)) (.spC (.lf 36653246 47782622) (.lf 36653246 47782622))) (.spC (.spC (.lf 36546107 47604070) (.lf 36546107 47604070)) (.spC (.lf 36474798 47461451) (.lf 36474798 47461451)))))) (.spC (.spC (.spC (.spC (.spC (.lf 36409611 47295448) (.spT (.lf 36986348 36986348) (.lf 36409611 47277670))) (.spC (.spT (.lf 36930764 36930764) (.lf 36374081 47206627)) (.spT (.lf 36876839 36876839) (.lf 36338577 47135618)))) (.spC (.spC (.spT (.lf 36824520 36824520) (.lf 36320816 47082345)) (.spT (.lf 36773760 36773760) (.lf 36285364 47011440))) (.spC (.spT (.lf 36724509 36724509) (.lf 36267638 46958270)) (.spT (.lf 36676724 36676724) (.lf 36249937 46905170))))) (.spC (.spC (.spC (.spT (.lf 36630360 36630360) (.lf 36214675 46834602)) (.spT (.lf 36585375 36585375) (.lf 36197001 46781579))) (.spC (.spT (.lf 36541728 36541728) (.lf 36161652 46728521)) (.spT (.lf 36499381 36499381) (.lf 36143995 46675550)))) (.spC (.spC (.spT (.lf 36458297 36458297) (.lf 36126372 46622579)) (.spT (.lf 36418438 36418438) (.lf 36108732 46587299))) (.spC (.spT (.lf 36379771 36379771) (.lf 36091093 46534362)) (.spT (.lf 36342261 36342261) (.lf 36073470 46481494)))))) (.spC (.spC (.spC (.spC (.spT (.lf 36305878 36305878) (.lf 36056438 46447903)) (.spT (.lf 36270588 36270588) (.lf 36038833 46395086))) (.spC (.spT (.lf 36236363 36236363) (.lf 36038833 46359901)) (.spT (.lf 36203174 36203174) (.lf 36021244 46324724)))) (.spC (.spC (.spT (.lf 36170993 36170993) (.lf 36003647 46271941)) (.spT (.lf 36139792 36139792) (.lf 35986067 46236781))) (.spC (.spT (.lf 36109546 36109546) (.lf 35986076 46201656)) (.spT (.lf 36080229 36080229) (.lf 35968504 46166513))))) (.spC (.spC (.spC (.spT (.lf 36051818 36051818) (.lf 35968581 46131584)) (.spT (.lf 36024288 36024288) (.lf 35951027 46096476))) (.spC (.spT (.lf 35997618 35997618) (.lf 35951019 46061359)) (.spT (.lf 35971785 35971785) (.lf 35933473 46026268)))) (.spC (.spC (.spT (.lf 35946768 35946768) (.lf 35933473 46008722)) (.spT (.lf 35922546 35922546) (.lf 35915927 45973631))) (.spC (.spT (.lf 35899100 35899100) (.lf 35915936 45938565)) (.spT (.lf 35876411 35876411) (.lf 35915936 45921028)))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩) (by decide +kernel) c4_B4_sub_30_p0 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩) (by decide +kernel) c4_B4_sub_30_p1 c4_B4_sub_30_p2)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩) (by decide +kernel) c4_B4_sub_30_p3 c4_B4_sub_30_p4) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩) (by decide +kernel) c4_B4_sub_30_p5 c4_B4_sub_30_p6)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩) (by decide +kernel) c4_B4_sub_30_p7 c4_B4_sub_30_p8) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩) (by decide +kernel) c4_B4_sub_30_p9 c4_B4_sub_30_p10))))

private theorem c4_B4_sub_31_p0 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 64976881 64976881) (.lf 63728857 85020047)) (.spT (.lf 64754536 64754536) (.lf 63635550 84740125))) (.spC (.spT (.lf 64552941 64552941) (.lf 63542516 84492033)) (.spT (.lf 64370232 64370232) (.lf 63449481 84274953)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_31_p1 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 64204756 64204756) (.lf 63387549 84057842)) (.spT (.lf 64055042 64055042) (.lf 63325677 83841291))) (.spC (.spT (.lf 63919777 63919777) (.lf 63294741 83686521)) (.spT (.lf 63797784 63797784) (.lf 63294741 83531993)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_31_p2 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 63688009 63688009) (.lf 63233592 83379481)) (.spT (.lf 63589500 63589500) (.lf 63233592 83255978))) (.spC (.spT (.lf 63501400 63501400) (.lf 63233592 83132475)) (.spT (.lf 63422931 63422931) (.lf 63233592 83008972)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_31_p3 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 63353390 63353390) (.lf 63233577 82916390)) (.spT (.lf 63292137 63292137) (.lf 63264453 82854638))) (.spC (.spT (.lf 63238589 63238589) (.lf 63264453 82761966)) (.spT (.lf 63192215 63192215) (.lf 63295359 82700154)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_31_p4 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 63152529 63152529) (.lf 63324834 82638324)) (.spT (.lf 63119084 63119084) (.lf 63355754 82576483))) (.spC (.spT (.lf 63091473 63091473) (.lf 63386675 82545563)) (.spT (.lf 63069320 63069320) (.lf 63448606 82514597)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_31_p5 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 63052280 63052280) (.lf 63479708 82483586)) (.spT (.lf 63040035 63040035) (.lf 63541730 82452575))) (.spC (.spT (.lf 63032289 63032289) (.lf 63572741 82421549)) (.spT (.lf 63028771 63028771) (.lf 63634854 82421549)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_31_p6 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 63029230 63029230) (.lf 63696726 82390280)) (.spT (.lf 63033432 63033432) (.lf 63758960 82390280))) (.spC (.spT (.lf 63041160 63041160) (.lf 63821255 82390280)) (.spT (.lf 63052214 63052214) (.lf 63883611 82390280)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_31_p7 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 63066406 63066406) (.lf 63946028 82390219)) (.spT (.lf 63083561 63083561) (.lf 64039745 82421457))) (.spC (.spT (.lf 63103517 63103517) (.lf 64102299 82421488)) (.spT (.lf 54640448 70171235) (.lf 64164930 82452803)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_31 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 64976881 64976881) (.lf 63728857 85020047)) (.spT (.lf 64754536 64754536) (.lf 63635550 84740125))) (.spC (.spT (.lf 64552941 64552941) (.lf 63542516 84492033)) (.spT (.lf 64370232 64370232) (.lf 63449481 84274953)))) (.spC (.spC (.spT (.lf 64204756 64204756) (.lf 63387549 84057842)) (.spT (.lf 64055042 64055042) (.lf 63325677 83841291))) (.spC (.spT (.lf 63919777 63919777) (.lf 63294741 83686521)) (.spT (.lf 63797784 63797784) (.lf 63294741 83531993))))) (.spC (.spC (.spC (.spT (.lf 63688009 63688009) (.lf 63233592 83379481)) (.spT (.lf 63589500 63589500) (.lf 63233592 83255978))) (.spC (.spT (.lf 63501400 63501400) (.lf 63233592 83132475)) (.spT (.lf 63422931 63422931) (.lf 63233592 83008972)))) (.spC (.spC (.spT (.lf 63353390 63353390) (.lf 63233577 82916390)) (.spT (.lf 63292137 63292137) (.lf 63264453 82854638))) (.spC (.spT (.lf 63238589 63238589) (.lf 63264453 82761966)) (.spT (.lf 63192215 63192215) (.lf 63295359 82700154)))))) (.spC (.spC (.spC (.spC (.spT (.lf 63152529 63152529) (.lf 63324834 82638324)) (.spT (.lf 63119084 63119084) (.lf 63355754 82576483))) (.spC (.spT (.lf 63091473 63091473) (.lf 63386675 82545563)) (.spT (.lf 63069320 63069320) (.lf 63448606 82514597)))) (.spC (.spC (.spT (.lf 63052280 63052280) (.lf 63479708 82483586)) (.spT (.lf 63040035 63040035) (.lf 63541730 82452575))) (.spC (.spT (.lf 63032289 63032289) (.lf 63572741 82421549)) (.spT (.lf 63028771 63028771) (.lf 63634854 82421549))))) (.spC (.spC (.spC (.spT (.lf 63029230 63029230) (.lf 63696726 82390280)) (.spT (.lf 63033432 63033432) (.lf 63758960 82390280))) (.spC (.spT (.lf 63041160 63041160) (.lf 63821255 82390280)) (.spT (.lf 63052214 63052214) (.lf 63883611 82390280)))) (.spC (.spC (.spT (.lf 63066406 63066406) (.lf 63946028 82390219)) (.spT (.lf 63083561 63083561) (.lf 64039745 82421457))) (.spC (.spT (.lf 63103517 63103517) (.lf 64102299 82421488)) (.spT (.lf 54640448 70171235) (.lf 64164930 82452803))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩) (by decide +kernel) c4_B4_sub_31_p0 c4_B4_sub_31_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩) (by decide +kernel) c4_B4_sub_31_p2 c4_B4_sub_31_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩) (by decide +kernel) c4_B4_sub_31_p4 c4_B4_sub_31_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩) (by decide +kernel) c4_B4_sub_31_p6 c4_B4_sub_31_p7)))

private theorem c4_B4_sub_32_p0 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 96999234 130147406) (.lf 113907357 153284838)) (.spT (.lf 97188871 129990825) (.lf 114130050 153173491))) (.spC (.spT (.lf 97474255 129866860) (.lf 114465180 153117600)) (.spT (.lf 97760103 129798676) (.lf 114800855 153117600)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_32_p1 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 98093743 129773726) (.lf 115192652 153172234)) (.spT (.lf 97978004 129806291) (.lf 115586954 153284891))) (.spC (.spT (.lf 98313876 129895290) (.lf 115983190 153454375)) (.spT (.lf 98650402 129984794) (.lf 116380198 153624522)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_32_p2 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 99081267 130104164) (.lf 116888500 153847141)) (.spT (.lf 99420421 130251525) (.lf 117288607 154075774))) (.spC (.spT (.lf 99858375 130433265) (.lf 117805272 154362461)) (.spT (.lf 100200189 130639388) (.lf 118208518 154650494)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_32_p3 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 100592485 130776953) (.lf 118671319 154882065)) (.spT (.lf 100986579 131031207) (.lf 119136241 155230756))) (.spC (.spT (.lf 101430948 131216267) (.lf 119660473 155522300)) (.spT (.lf 101407863 131049411) (.lf 120187097 155931896)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_32 :
    evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 96999234 130147406) (.lf 113907357 153284838)) (.spT (.lf 97188871 129990825) (.lf 114130050 153173491))) (.spC (.spT (.lf 97474255 129866860) (.lf 114465180 153117600)) (.spT (.lf 97760103 129798676) (.lf 114800855 153117600)))) (.spC (.spC (.spT (.lf 98093743 129773726) (.lf 115192652 153172234)) (.spT (.lf 97978004 129806291) (.lf 115586954 153284891))) (.spC (.spT (.lf 98313876 129895290) (.lf 115983190 153454375)) (.spT (.lf 98650402 129984794) (.lf 116380198 153624522))))) (.spC (.spC (.spC (.spT (.lf 99081267 130104164) (.lf 116888500 153847141)) (.spT (.lf 99420421 130251525) (.lf 117288607 154075774))) (.spC (.spT (.lf 99858375 130433265) (.lf 117805272 154362461)) (.spT (.lf 100200189 130639388) (.lf 118208518 154650494)))) (.spC (.spC (.spT (.lf 100592485 130776953) (.lf 118671319 154882065)) (.spT (.lf 100986579 131031207) (.lf 119136241 155230756))) (.spC (.spT (.lf 101430948 131216267) (.lf 119660473 155522300)) (.spT (.lf 101407863 131049411) (.lf 120187097 155931896)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩) (by decide +kernel) c4_B4_sub_32_p0 c4_B4_sub_32_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩) (by decide +kernel) c4_B4_sub_32_p2 c4_B4_sub_32_p3))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 38406618 50921503) (.lf 38406618 50921503)) (.spC (.lf 37959162 50250319) (.lf 37959162 50250319))) (.spC (.spC (.lf 37664284 49623167) (.lf 37664284 49623167)) (.spC (.lf 37334859 49110728) (.lf 37280169 48983118)))) (.spC (.spC (.spC (.lf 37085413 48610812) (.spC (.lf 37012981 48502163) (.lf 37012981 48502163))) (.spC (.spC (.lf 36940549 48321224) (.lf 36940549 48321224)) (.spC (.lf 36832535 48105197) (.lf 36832535 48105197)))) (.spC (.spC (.spC (.lf 36724904 47943854) (.lf 36724904 47943854)) (.spC (.lf 36653246 47782622) (.lf 36653246 47782622))) (.spC (.spC (.lf 36546107 47604070) (.lf 36546107 47604070)) (.spC (.lf 36474798 47461451) (.lf 36474798 47461451)))))) (.spC (.spC (.spC (.spC (.spC (.lf 36409611 47295448) (.spT (.lf 36986348 36986348) (.lf 36409611 47277670))) (.spC (.spT (.lf 36930764 36930764) (.lf 36374081 47206627)) (.spT (.lf 36876839 36876839) (.lf 36338577 47135618)))) (.spC (.spC (.spT (.lf 36824520 36824520) (.lf 36320816 47082345)) (.spT (.lf 36773760 36773760) (.lf 36285364 47011440))) (.spC (.spT (.lf 36724509 36724509) (.lf 36267638 46958270)) (.spT (.lf 36676724 36676724) (.lf 36249937 46905170))))) (.spC (.spC (.spC (.spT (.lf 36630360 36630360) (.lf 36214675 46834602)) (.spT (.lf 36585375 36585375) (.lf 36197001 46781579))) (.spC (.spT (.lf 36541728 36541728) (.lf 36161652 46728521)) (.spT (.lf 36499381 36499381) (.lf 36143995 46675550)))) (.spC (.spC (.spT (.lf 36458297 36458297) (.lf 36126372 46622579)) (.spT (.lf 36418438 36418438) (.lf 36108732 46587299))) (.spC (.spT (.lf 36379771 36379771) (.lf 36091093 46534362)) (.spT (.lf 36342261 36342261) (.lf 36073470 46481494)))))) (.spC (.spC (.spC (.spC (.spT (.lf 36305878 36305878) (.lf 36056438 46447903)) (.spT (.lf 36270588 36270588) (.lf 36038833 46395086))) (.spC (.spT (.lf 36236363 36236363) (.lf 36038833 46359901)) (.spT (.lf 36203174 36203174) (.lf 36021244 46324724)))) (.spC (.spC (.spT (.lf 36170993 36170993) (.lf 36003647 46271941)) (.spT (.lf 36139792 36139792) (.lf 35986067 46236781))) (.spC (.spT (.lf 36109546 36109546) (.lf 35986076 46201656)) (.spT (.lf 36080229 36080229) (.lf 35968504 46166513))))) (.spC (.spC (.spC (.spT (.lf 36051818 36051818) (.lf 35968581 46131584)) (.spT (.lf 36024288 36024288) (.lf 35951027 46096476))) (.spC (.spT (.lf 35997618 35997618) (.lf 35951019 46061359)) (.spT (.lf 35971785 35971785) (.lf 35933473 46026268)))) (.spC (.spC (.spT (.lf 35946768 35946768) (.lf 35933473 46008722)) (.spT (.lf 35922546 35922546) (.lf 35915927 45973631))) (.spC (.spT (.lf 35899100 35899100) (.lf 35915936 45938565)) (.spT (.lf 35876411 35876411) (.lf 35915936 45921028)))))))) = true) ∧
    (evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 64976881 64976881) (.lf 63728857 85020047)) (.spT (.lf 64754536 64754536) (.lf 63635550 84740125))) (.spC (.spT (.lf 64552941 64552941) (.lf 63542516 84492033)) (.spT (.lf 64370232 64370232) (.lf 63449481 84274953)))) (.spC (.spC (.spT (.lf 64204756 64204756) (.lf 63387549 84057842)) (.spT (.lf 64055042 64055042) (.lf 63325677 83841291))) (.spC (.spT (.lf 63919777 63919777) (.lf 63294741 83686521)) (.spT (.lf 63797784 63797784) (.lf 63294741 83531993))))) (.spC (.spC (.spC (.spT (.lf 63688009 63688009) (.lf 63233592 83379481)) (.spT (.lf 63589500 63589500) (.lf 63233592 83255978))) (.spC (.spT (.lf 63501400 63501400) (.lf 63233592 83132475)) (.spT (.lf 63422931 63422931) (.lf 63233592 83008972)))) (.spC (.spC (.spT (.lf 63353390 63353390) (.lf 63233577 82916390)) (.spT (.lf 63292137 63292137) (.lf 63264453 82854638))) (.spC (.spT (.lf 63238589 63238589) (.lf 63264453 82761966)) (.spT (.lf 63192215 63192215) (.lf 63295359 82700154)))))) (.spC (.spC (.spC (.spC (.spT (.lf 63152529 63152529) (.lf 63324834 82638324)) (.spT (.lf 63119084 63119084) (.lf 63355754 82576483))) (.spC (.spT (.lf 63091473 63091473) (.lf 63386675 82545563)) (.spT (.lf 63069320 63069320) (.lf 63448606 82514597)))) (.spC (.spC (.spT (.lf 63052280 63052280) (.lf 63479708 82483586)) (.spT (.lf 63040035 63040035) (.lf 63541730 82452575))) (.spC (.spT (.lf 63032289 63032289) (.lf 63572741 82421549)) (.spT (.lf 63028771 63028771) (.lf 63634854 82421549))))) (.spC (.spC (.spC (.spT (.lf 63029230 63029230) (.lf 63696726 82390280)) (.spT (.lf 63033432 63033432) (.lf 63758960 82390280))) (.spC (.spT (.lf 63041160 63041160) (.lf 63821255 82390280)) (.spT (.lf 63052214 63052214) (.lf 63883611 82390280)))) (.spC (.spC (.spT (.lf 63066406 63066406) (.lf 63946028 82390219)) (.spT (.lf 63083561 63083561) (.lf 64039745 82421457))) (.spC (.spT (.lf 63103517 63103517) (.lf 64102299 82421488)) (.spT (.lf 54640448 70171235) (.lf 64164930 82452803))))))) = true) ∧
    (evalC4Tree fn4_B4_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 96999234 130147406) (.lf 113907357 153284838)) (.spT (.lf 97188871 129990825) (.lf 114130050 153173491))) (.spC (.spT (.lf 97474255 129866860) (.lf 114465180 153117600)) (.spT (.lf 97760103 129798676) (.lf 114800855 153117600)))) (.spC (.spC (.spT (.lf 98093743 129773726) (.lf 115192652 153172234)) (.spT (.lf 97978004 129806291) (.lf 115586954 153284891))) (.spC (.spT (.lf 98313876 129895290) (.lf 115983190 153454375)) (.spT (.lf 98650402 129984794) (.lf 116380198 153624522))))) (.spC (.spC (.spC (.spT (.lf 99081267 130104164) (.lf 116888500 153847141)) (.spT (.lf 99420421 130251525) (.lf 117288607 154075774))) (.spC (.spT (.lf 99858375 130433265) (.lf 117805272 154362461)) (.spT (.lf 100200189 130639388) (.lf 118208518 154650494)))) (.spC (.spC (.spT (.lf 100592485 130776953) (.lf 118671319 154882065)) (.spT (.lf 100986579 131031207) (.lf 119136241 155230756))) (.spC (.spT (.lf 101430948 131216267) (.lf 119660473 155522300)) (.spT (.lf 101407863 131049411) (.lf 120187097 155931896)))))) = true) :=
  ⟨c4_B4_sub_30, c4_B4_sub_31, c4_B4_sub_32⟩
